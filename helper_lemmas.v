From Stdlib Require Import Utf8.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import Relations.


Lemma Forall_transitive [A : Type] [R : relation A] (TRAN: transitive _ R)
      (x y : A) (Rxy: R x y) (ys : list A) (FORALL: Forall (R y) ys):
  Forall (R x) ys.
Proof.
  induction FORALL; constructor; eauto.
Qed.

Lemma ForallOrdPairs_Forall [A : Type] [R : relation A] (TRAN: transitive _ R)
      (x y : A) (Rxy: R x y) (ys : list A) (FOP: ForallOrdPairs R (y :: ys)):
  Forall (R x) (y :: ys).
Proof.
  constructor; [assumption | ].
  inversion FOP; subst. rename H1 into FORALL; clear H2.
  inversion FORALL; subst; constructor; eauto using Forall_transitive. 
Qed.

