module

public import SigmaModel.Proofs.Step.WindowRetained.TaylorRemainder
public import SigmaModel.Proofs.Exp.WeightFactor.JetPairs

/-! Joint Taylor remainder from a common pointwise ordinary derivative bound (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open LiftFlatScore Filter
open scoped Topology

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A derivative in a fixed direction of length at most one drops one order
without increasing the bound on the remaining derivatives. -/
theorem jet_direction {r : ℕ} {f : E → W} {x : E} {B : ℝ}
    (hf : LiftFlatScore.JetAt (r+1) f x B) (v : E) (hv : ‖v‖ ≤ 1) :
    LiftFlatScore.JetAt r (fun y => fderiv ℝ f y v) x B := by
  let L : (E →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W v
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    exact (A.le_opNorm v).trans (by linarith [mul_le_of_le_one_right (norm_nonneg A) hv])
  have hD : LiftFlatScore.JetAt r (fderiv ℝ f) x B := by
    refine ⟨hf.smooth.fderiv_right (by simp), fun j hj => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.norm_le (j+1) (by omega)
  exact (hD.map L).mono (mul_le_of_le_one_left hf.nonneg hL)

private noncomputable def timeDerivative (p : ℕ) (F : ℝ × V → W) : ℝ × V → W :=
  (fun f : ℝ × V → W => fun z => fderiv ℝ f z (1, 0))^[p] F

private theorem timeDerivative_jet {p r : ℕ} {F : ℝ × V → W} {x : ℝ × V} {B : ℝ}
    (h : LiftFlatScore.JetAt (p+r) F x B) :
    LiftFlatScore.JetAt r (timeDerivative p F) x B := by
  induction p generalizing F with
  | zero => simpa [timeDerivative] using h
  | succ p ih =>
    have h' : LiftFlatScore.JetAt (p+r+1) F x B := by
      rwa [show p+r+1 = p+1+r by omega]
    have hh := jet_direction h' (1, (0 : V)) (by simp)
    rw [timeDerivative, Function.iterate_succ_apply]
    exact ih hh

private theorem timeDerivative_eq {F : ℝ → V → W} {p : ℕ} {t : ℝ} {x : V}
    (h : ContDiffAt ℝ p (Function.uncurry F) (t,x)) :
    timeDerivative p (Function.uncurry F) (t,x) = iteratedDeriv p (fun u => F u x) t := by
  induction p generalizing t x with
  | zero => rfl
  | succ p ih =>
    have hnear : ∀ᶠ u in 𝓝 t,
        ContDiffAt ℝ (p+1 : ℕ) (Function.uncurry F) (u,x) :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (h.eventually (by simp))
    have he : (fun u => timeDerivative p (Function.uncurry F) (u,x)) =ᶠ[𝓝 t]
        fun u => iteratedDeriv p (fun u => F u x) u := by
      filter_upwards [hnear] with u hu
      exact ih (hu.of_le (by exact_mod_cast Nat.le_succ p))
    rw [iteratedDeriv_succ, ← he.deriv_eq]
    have hD : ContDiffAt ℝ 1 (timeDerivative p (Function.uncurry F)) (t,x) := by
      have hh : LiftFlatScore.JetAt (p+1) (Function.uncurry F) (t,x)
          (∑ j ∈ Finset.range (p+2), ‖iteratedFDeriv ℝ j (Function.uncurry F) (t,x)‖) :=
        ⟨h, fun j hj => Finset.single_le_sum
          (f := fun k => ‖iteratedFDeriv ℝ k (Function.uncurry F) (t,x)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))⟩
      exact (timeDerivative_jet (p := p) (r := 1) hh).smooth
    have ha : HasDerivAt (fun u : ℝ => (u,x)) (1, (0 : V)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hd := (hD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ha
    have hd' : HasDerivAt (fun u => timeDerivative p (Function.uncurry F) (u,x))
        (fderiv ℝ (timeDerivative p (Function.uncurry F)) (t,x) (1,0)) t := hd
    rw [hd'.deriv, timeDerivative, Function.iterate_succ_apply']
    rfl

/-- A joint derivative bound controls the spatial jet of any lower time partial. -/
theorem time_partial_jet {p r : ℕ} {F : ℝ → V → W} {t : ℝ} {x : V} {B : ℝ}
    (h : LiftFlatScore.JetAt (p+r) (Function.uncurry F) (t,x) B) :
    LiftFlatScore.JetAt r (fun y => iteratedDeriv p (fun u => F u y) t) x B := by
  let L := ContinuousLinearMap.inr ℝ ℝ V
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ V
  have h' : LiftFlatScore.JetAt r (timeDerivative p (Function.uncurry F)) ((t,0) + L x) B := by
    simpa [L] using timeDerivative_jet h
  have hh := LiftFlatScore.JetAt.affine L (t,0) h'
  rw [max_eq_left hL, one_pow, mul_one] at hh
  apply hh.congr
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (p+r : ℕ) (Function.uncurry F) (t,y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (h.smooth.eventually (by exact_mod_cast (ENat.natCast_ne_top (p+r))))
  filter_upwards [hnear] with y hy
  simpa [L] using (timeDerivative_eq (F := F) (p := p) (t := t) (x := y)
    (hy.of_le (by exact_mod_cast Nat.le_add_right p r))).symm

/-- Taylor's estimate after division by the strength denominator, with a bound only
on the joint derivatives of the numerator on the segment. -/
theorem joint_divided_remainder {F : ℝ → V → ℝ} {p r d : ℕ} {g : ℝ} {x : V} {B : ℝ}
    (hp : 0 < p) (hd : d ≤ p) (hg : 0 < g) (hB : 0 ≤ B)
    (h : ∀ t ∈ Set.Icc 0 g, LiftFlatScore.JetAt (p+r) (Function.uncurry F) (t,x) B) :
    LiftFlatScore.JetAt r (fun y => (g ^ d)⁻¹ * (F g y -
      ∑ k ∈ Finset.range p, (g ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun t => F t y) 0)) x ((r.factorial : ℝ) * ((r+1)*B*g^(p-d))) := by
  have hcoeff (k : ℕ) (hk : k < p) : ContDiffAt ℝ r
      (fun y => iteratedDeriv k (fun t => F t y) 0) x := by
    have hh := h 0 ⟨le_rfl,hg.le⟩
    have h' : LiftFlatScore.JetAt (k+r) (Function.uncurry F) (0,x) B :=
      ⟨hh.smooth.of_le (by exact_mod_cast (show k+r ≤ p+r by omega)),
        fun j hj => hh.norm_le j (by omega)⟩
    exact (time_partial_jet h').smooth
  have hs : ContDiffAt ℝ r (F g) x :=
    ((h g ⟨hg.le,le_rfl⟩).smooth.of_le
      (by exact_mod_cast Nat.le_add_left r p)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hR : ContDiffAt ℝ r (fun y => (g ^ d)⁻¹ * (F g y -
      ∑ k ∈ Finset.range p, (g ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun t => F t y) 0)) x :=
    contDiffAt_const.mul (hs.sub (ContDiffAt.sum fun k hk =>
      contDiffAt_const.mul (hcoeff k (Finset.mem_range.mp hk))))
  have hRem := WindowRetained.divided_taylor_remainder F p r d g x ((r+1)*B)
    hp hd hg (by positivity) (fun t ht => (h t ht).smooth)
    (fun t ht => WeightFactor.jetNorm_le_of_jetAt (time_partial_jet (h t ht))) hcoeff
  refine WeightFactor.jetAt_of_jetNorm hR (hRem.trans ?_)
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos p)

end SigmaModel.LowExpansionAux
