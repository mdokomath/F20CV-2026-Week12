From Stdlib Require Import Utf8.
From Stdlib Require Import Arith.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import Permutation.
From Stdlib Require Import Relations.
From Stdlib Require Import Program.
Require Import helper_lemmas.

Set Default Goal Selector "!".

Definition Sorted (xs : list nat) := ForallOrdPairs le xs.

(* Insert implemented in a fully specified way:
   - the list argument has to be a sorted list
   - the return value is a sorted list that is a permutation of the input
*)
Program Fixpoint insert (x : nat) (ys : list nat) (SORT: Sorted ys)
  : {zs : list nat | Sorted zs ∧ Permutation (x :: ys) zs}  :=
  match ys with
  | [] => [x]
  | y :: ys => match (x <=? y) with
               | true => x :: y :: ys
               | false => y :: insert x ys _
               end
  end.
Next Obligation.
  split; now constructor.
Defined.
Next Obligation.
  rename Heq_anonymous into LE. symmetry in LE. apply Nat.leb_le in LE.
  split.
  - constructor; [ | assumption].
    now apply (ForallOrdPairs_Forall Nat.le_trans).
  - now constructor.
Defined.
Next Obligation.
  now inversion SORT.
Defined.
Final Obligation. 
  rename x0 into zs, s into SORT', p into PERM, Heq_anonymous into LE.
  symmetry in LE; apply Nat.leb_nle, Nat.nle_gt, Nat.lt_le_incl in LE.
  split; [ | now eauto using Permutation_trans, perm_swap, perm_skip].
  constructor; [ | assumption].
  rewrite <- PERM.
  constructor; [assumption | ].
  apply (ForallOrdPairs_Forall Nat.le_trans _ _ (Nat.le_refl _)) in SORT.
  now inversion SORT.
Defined.


(* It's nice to have these two lemmas for the sake of convenience. *)
Program Lemma Sorted_insert x ys SORT: Sorted (insert x ys SORT).
Proof.
  now destruct (insert x ys SORT) as [zs [PERM SORT']].
Qed.

Program Lemma Permutation_insert x ys SORT: Permutation (x :: ys) (insert x ys SORT).
Proof.
  now destruct (insert x ys SORT) as [zs [PERM SORT']].
Qed.

(* Sort implemented in a fully specified way.
   The return value is the sorted permutation of the input.
*)
Program Fixpoint sort (xs : list nat) 
                 : {zs : list nat | Sorted zs ∧ Permutation xs zs} :=
  match xs with
  | [] => []
  | y :: ys => insert y (sort ys) _
  end.
Next Obligation.
  split; constructor.
Defined.
Final Obligation.
  split.
  - apply Sorted_insert.
  - eapply Permutation_trans.
      2: now apply Permutation_insert.
    apply perm_skip.
    now destruct (sort ys) as [zs [SORT PERM]].
Defined.


(* We really can run the above code: *)
Compute sort [2; 4; 1; 7; 99; 11; 0].
(* The correctness certificate is a part of the input!
   Which is why the computation takes a while. *)

(* If we do not care about the certifiate and only want to see the result,
   we can project out the data part of sort's output: *)
Compute ` (sort [2; 4; 1; 7; 99; 11; 0]). 
   
   
(* Running functions that always compute the certificate is not really practical,
   even if we discard the certificate at the end. 
   
   It would be great if we could somehow extract the computational part of the 
   certified function. 
   
   We can! Rocq supports code extraction to various languages! 
*)
 
From Stdlib Require Import ExtrOcamlNatInt.
Set Extraction Output Directory "./ocaml".
Extraction "NatSort.ml" sort.
 
    