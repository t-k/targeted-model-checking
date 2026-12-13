module Reuse

type clause = nat
type valuation = nat -> bool
type formula = clause -> bool

let satisfies (eval:valuation -> clause -> bool) (v:valuation) (f:formula) =
  forall (c:clause). f c ==> eval v c

let unsat (eval:valuation -> clause -> bool) (f:formula) =
  forall (v:valuation). ~(satisfies eval v f)

let strengthen (eval:valuation -> clause -> bool) (old fresh:formula)
  : Lemma
    (requires (unsat eval old /\ (forall (c:clause). old c ==> fresh c)))
    (ensures (unsat eval fresh)) = ()
