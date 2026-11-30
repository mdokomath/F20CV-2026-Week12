From Stdlib Require Import Utf8.
From Stdlib Require Import List. Import ListNotations.


(* Proofs are also data! 
   We can have data types that contains proofs of certain properties. *)

Inductive ListOfLength (n : nat) (A : Type) := LList (l : list A) (LEN: length l = n).

Check LList 0 bool [] (length_nil _).

Example length_234: length [2; 3; 4] = 3.
Proof. 
  reflexivity.
Qed.
  
Check LList _ _ [2; 3; 4] length_234.


(* We can write functions that compute on types containing proofs. *)

Lemma length_app' [m n : nat] [A : Type] [xs ys : list A] 
                  (LENxs: length xs = m) (LENys: length ys = n):
  length (xs ++ ys) = m + n.
Proof.
  rewrite length_app; congruence.
Qed.

Definition LLapp [A : Type] [m n : nat] (xs : ListOfLength m A) (ys : ListOfLength n A) 
           : ListOfLength (m + n) A :=
  match xs, ys with
  | LList _ _ xs' LENxs, LList _ _ ys' LENys 
    => LList _ _ (xs' ++ ys') (length_app' LENxs LENys)
  end.
  
Definition L234 := LList _ _ [2; 3; 4] length_234.

Compute LLapp L234 L234.


(* It's a bit annoying to have to think of all the needed lemmas before writing 
   a definition. The Program library gives us a system where we are asked to prove 
   the needed lemmas `after' we state the definition. (Well, not really after, 
   but we are asked to interactively provide proofs as part of the process of 
   providing a definition).
*)

From Stdlib Require Import Program.

Program Definition LLapp2 [A : Type] [m n : nat] 
                          (xs : ListOfLength m A) (ys : ListOfLength n A) 
           : ListOfLength (m + n) A :=
  match xs, ys with
  | LList _ _ xs' LENxs, LList _ _ ys' LENys 
    => LList _ _ (xs' ++ ys') _
  end.
Final Obligation.
  apply length_app.
Defined.

Program Example bxs := LList 3 bool [true; false; true] _.

Print bxs.

Program Example bys := LList 2 bool [true; true] _.

Print bys.

Compute LLapp2 bxs bys.


(* Types of the form ``object x for which some propery (P x) holds'' such as 
   our ListOfLength, are very common, so there is a standard way of expressing 
   them in Rocq. *)
   
Print sig. (* σ-type *)

Definition ListOfLength' (n : nat) (A : Type) := {l : list A | length l = n}.
                                                 (* sig (λ l : list A,  length l = n) *)

(* Let's see what an element of {xs : list A | length xs = n} looks like: *)
Goal ∀ (xs : ListOfLength' 7 bool), xs = xs.
Proof.
  intros xs.
  destruct xs as [ys LEN] eqn:XS.
Abort.

(* Within a Program context, Rocq behaves smartly enough, implicitly projecting the 
   ``data part'' elements of a σ-type when needed, as well as injecting the data into 
   a σ-type, leaving the proof to be filled-out later. *)

Program Definition LLapp' [A : Type] [m n : nat] 
                          (xs : ListOfLength' m A) (ys : ListOfLength' n A) 
                   : ListOfLength' (m + n) A :=
  (xs ++ ys).
Final Obligation.
  destruct xs as [xs LENxs], ys as [ys LENys]. simpl.
  subst. apply length_app.
Defined.


                   








