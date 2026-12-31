module

public import SigmaModel.Proofs.Exp.Integrands.Incoming
public import SigmaModel.Proofs.Exp.Integrands.Local
public import SigmaModel.Proofs.Exp.Integrands.Matrix
public import SigmaModel.Proofs.Exp.Integrands.Tails

/-!
# Optional factors for IntegrandBounded (L1435, L1481–L1486, L1598–L1656)

Bound the finite product of factors on the output guard, then compose its measurable
representative with the sampled configuration. Matrix convergence is used before summing
the fixed-parent quadratic terms.
-/

public section

namespace SigmaModel
namespace IntegrandBounded

open BoundedMeasurable Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

omit [AddCommGroup G] in
private theorem bm_powerPart (r : Fin 3) {f : Config G n → 𝕜}
    (hf : BoundedMeasurable f) : BoundedMeasurable (fun q => StepOn.powerPart r (f q)) := by
  apply hf.comp_continuous
  unfold StepOn.powerPart
  split_ifs <;> fun_prop

private theorem bm_masked_loc (hK : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1/4)
    (o : G') (P : Finset G') (r : Fin 3) :
    BoundedMeasurable (fun q => X.factor ⟨B,m,V,q⟩ (.term .loc o P r)) := by
  classical
  let a (q : Config G n) := X.att ⟨B,m,V,q⟩ (insert o P)
  let f (q : Config G n) : 𝕜 := if P = ∅ then (locClipped X B m V q o : 𝕜) else 0
  have hf : BoundedMeasurable f := by
    by_cases hP : P = ∅
    · simpa [f,hP] using (bm_locClipped X B m V o).ofReal (𝕜 := 𝕜)
    · simpa [f,hP] using (const (Ω := Config G n) (0 : 𝕜))
  have hb := (bm_att X B m V (insert o P)).ofReal.mul (bm_powerPart r hf)
  have he (q : Config G n) : X.factor ⟨B,m,V,q⟩ (.term .loc o P r) =
      (a q : 𝕜) * StepOn.powerPart r (f q) := by
    change (a q : 𝕜) * StepOn.powerPart r (X.expo ⟨B,m,V,q⟩ .loc o P) = _
    by_cases hzero : a q = 0
    · simp [hzero]
    · simp only [StepOn.expo, f, locClipped_eq X B m V hK hsmall q o P hzero]
  simpa only [he] using hb

open Classical in
theorem bm_other_factor {r : ℕ} {K δ κ c A a : ℝ} {σ : ℕ → ℕ → ℝ}
    (hreg : X.IsRegular r K δ κ true)
    (hcoef : CoefBound X.poly σ a) (hc : 0 ≤ c)
    (hroot : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c X.O.root A A)
    (hK : 0 < X.Kc * X.u) (hu : 0 < X.u) (hsmall : X.Kc * X.u ≤ 1/4)
    (hwalk : ∀ o P,
      X.supp (.term (.mat 2) o P 0) ⊆ B →
      X.IsGood ⟨B,m,V,X.parent V⟩ (X.supp (.term (.mat 2) o P 0)) →
      ∀ R ⊆ P, ∀ x : X.freeIn ⟨B,m,V,X.parent V⟩ R, ∀ residual : Bool,
        let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
        let H := if residual then X.walkH s R else X.walkA s R
        let C := X.walkC s R
        let T := X.walkT s R
        (Summable fun j => |traceTerm C (chordMat H T) j x|) ∧
          ∀ z, Summable fun j => |tangentTerm X.b H C (chordMat H T) T z j x|)
    (l : StepLabel G G') (hS : X.supp l ⊆ B)
    (hg : X.IsGood ⟨B,m,V,X.parent V⟩ (X.supp l)) :
    BoundedMeasurable (fun q => X.factor ⟨B,m,V,q⟩ l) := by
  classical
  cases l with
  | fineMark e b => exact const _
  | blockMark Y => exact const _
  | outMark f => exact const _
  | old P J =>
    obtain ⟨N,hN,_⟩ := hreg.cover.bound
    exact (bm_att X B m V (X.place (.old P J))).ofReal.mul
      ⟨hreg.cover.measurable P J,N P J,hN P J⟩
  | prof p =>
    exact (bm_beyond X m 14 (rowPlace X.g X.T X.T' p)
      ((bm_att X B m V (X.place (.prof p))).mul
        ((bm_profile X V (fun _ => none) p).sub (const 1)))).ofReal
  | chart o =>
    let S := (X.free B m).filter fun x =>
      X.T.blockOf X.g X.T' x = o ∧ ¬ X.Near m 14 (X.T.sitePlace x)
    exact ((BoundedMeasurable.finsetProd S fun x _ => bounded_cutA X V x).sub (const 1)).ofReal
  | term k o P p =>
    have hS' : X.supp (.term (.mat 2) o P 0) ⊆ B := hS
    have hg' : X.IsGood ⟨B,m,V,X.parent V⟩ (X.supp (.term (.mat 2) o P 0)) := hg
    cases k with
    | loc => exact bm_masked_loc X B m V hK hsmall o P p
    | mat j =>
      let s : StepState n G G' := ⟨B,m,V,X.parent V⟩
      let f (R : Finset G') (x : X.freeIn s R) (q : Config G n) :=
        if j = 2 then ∑' l, X.matAt ⟨B,m,V,q⟩ R (l+2) x else X.matAt ⟨B,m,V,q⟩ R j x
      have hf (R : Finset G') (hR : R ⊆ P) (x : X.freeIn s R) : BoundedMeasurable (f R x) := by
        change BoundedMeasurable (fun q => f R x q)
        by_cases hj : j = 2
        · simpa only [f, hj, ite_true] using
            bm_matSeries X B m V R x (hwalk o P hS' hg' R hR x false)
        · simpa only [f, hj, ite_false] using bm_matAt X B m V R j x
      have hb : BoundedMeasurable (fun q => X.matExp ⟨B,m,V,q⟩ j o P) :=
        bm_walkSum X B m V o P f hf
      exact (bm_att X B m V (insert o P)).ofReal.mul (bm_powerPart p hb.ofReal)
    | res =>
      have hb : BoundedMeasurable (fun q => X.resExp ⟨B,m,V,q⟩ o P) :=
        bm_walkSum X B m V o P (fun R x q => X.resAt ⟨B,m,V,q⟩ R x) fun R hR x =>
          bm_resAt X B m V R x (hwalk o P hS' hg' R hR x)
      exact (bm_att X B m V (insert o P)).ofReal.mul (bm_powerPart p hb.ofReal)
    | tail =>
      have hb := (const X.b).mul ((bm_tailOut X B m V o P).sub
        (bm_tailIn X B m V hc hroot o P))
      exact (bm_att X B m V (insert o P)).ofReal.mul (bm_powerPart p hb.ofReal)
    | poly j =>
      exact (bm_att X B m V (insert o P)).ofReal.mul
        (bm_powerPart p (bm_polyExp X B m V hcoef (j+1) o P).ofReal)
    | smooth =>
      exact (bm_att X B m V (insert o P)).ofReal.mul
        (bm_powerPart p (bm_smoothExp X B m V hreg.smooth hu o P))

end IntegrandBounded
end SigmaModel

