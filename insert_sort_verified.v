From Stdlib Require Import Utf8.
From Stdlib Require Import Arith.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import Relations.
From Stdlib Require Import Permutation.
Require Import helper_lemmas.

Set Default Goal Selector "!".


Fixpoint insert (x : nat) (ys : list nat) :=
  match ys with
  | [] => [x]
  | y :: ys' => match (x <=? y) with
               | true => x :: ys
               | false => y :: insert x ys'
               end
  end.

Fixpoint sort (xs : list nat) :=
  match xs with
  | [] => []
  | y :: ys => insert y (sort ys)
  end.

(* Expressing sortedness of a list of naturals via the ForallOrdPairs predicate. *)
Definition Sorted (xs : list nat) := ForallOrdPairs le xs.

(* In order to say that (f xs) sorts xs, we need two things:
     1. (f xs) has to be sorted, and
     2. (f xs) has to be a permutation of xs.
*)
Definition is_sorting_algorithm (f : list nat → list nat) :=
  ∀ xs,  Sorted (f xs) ∧ Permutation xs (f xs).
  
(* ForallOrdPairs (+ other goodies):
   https://rocq-prover.org/doc/V9.1.0/stdlib/Stdlib.Lists.List.html
   
   Permutation:
   https://rocq-prover.org/doc/V9.1.0/stdlib/Stdlib.Sorting.Permutation.html
*)
  
Lemma Permutation_insert (x : nat) (ys : list nat): 
  Permutation (x :: ys) (insert x ys).
Proof.
  induction ys; simpl.
  - now constructor.
  - destruct (x <=? a); 
    eauto using Permutation_refl, Permutation_trans, perm_swap, perm_skip.
Qed. 
 
 Print Permutation_insert. 
 
Lemma Sorted_insert (x : nat) (ys : list nat) (SORT: Sorted ys): 
  Sorted (insert x ys).
Proof.
  induction ys; simpl.
  - now constructor.
  - destruct (x <=? a) eqn:LE.
    + apply Nat.leb_le in LE.
      constructor; [ | assumption].
      now apply (ForallOrdPairs_Forall Nat.le_trans).
    + apply Nat.leb_nle, Nat.nle_gt, Nat.lt_le_incl in LE.
      constructor.
      * rewrite <- Permutation_insert.
        constructor; [assumption | ].
        apply (ForallOrdPairs_Forall Nat.le_trans _ _ (Nat.le_refl _)) 
          in SORT.
        now inversion SORT.
      * apply IHys. 
        now inversion SORT.
Qed.

Lemma Sorted_sort: ∀ xs, Sorted (sort xs).
Proof.
  induction xs; simpl.
  - now constructor.
  - now apply Sorted_insert.
Qed.

Lemma Permutation_sort: ∀ xs, Permutation xs (sort xs).
Proof.
  induction xs; simpl.
  - now constructor.
  - rewrite <- Permutation_insert.
    now constructor.
Qed.

Theorem sort_sorts: is_sorting_algorithm sort.
Proof.
  split.
  - apply Sorted_sort.
  - apply Permutation_sort.
Qed.  
        
        
        
        
        