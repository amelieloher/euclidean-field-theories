module

public import Mathlib.Data.Pi.Interval
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Torus.Torus05

/-!
# YMFlow.Lib.Resolvent.RJ2

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.Fine`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open Matrix
open YMFlow
variable {N : ℕ}

theorem bne0 {b : ℕ} (hb : 1 ≤ b) : (b : ℝ) ≠ 0 := by
  have : (0 : ℝ) < b := by exact_mod_cast hb
  exact this.ne'

theorem kU_smul (c : ℝ) (x y : Dir → ℝ) : YMFlow.Lib.Misc.kU (c • x) (c • y) = c ^ 2 * YMFlow.Lib.Misc.kU x y := by
  simp only [YMFlow.Lib.Misc.kU, Pi.smul_apply, smul_eq_mul]
  ring

theorem Upsilon_smul (X : Lie N) (t c : ℝ) (x y : Dir → ℝ) :
    Upsilon X t (c • x) (c • y) = Upsilon X (c ^ 2 * t) x y := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, kU_smul]
  ring_nf

/-- Fine site data: positions `b⁻¹` times those of `dS`, coarse shifts the shifts by `bu`. -/
structure IsFine {S : Type} (b : ℕ) (dS dSf : SiteData S) : Prop where
  pos : ∀ s, dSf.pos s = (b : ℝ)⁻¹ • dS.pos s
  shift : ∀ u s, dSf.shift u s = dS.shift (coarseZ b u) s

theorem isFine_link (b : ℕ) : IsFine b linkSites (fineLinkSites b) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem isFine_pt (b : ℕ) : IsFine b ptSites (finePtSites b) := ⟨fun _ => rfl, fun _ _ => rfl⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open YMFlow
variable {N : ℕ}
variable {S S' : Type} {b : ℕ} {dS dSf : SiteData S} {dS' dS'f : SiteData S'}

theorem cb_eq (b : ℕ) : YMFlow.Lib.Gaussian.cb b = ((b : ℝ)⁻¹) ^ 2 := by rw [YMFlow.Lib.Gaussian.cb, inv_pow]

theorem frame_fine (hf : IsFine b dS dSf) (hf' : IsFine b dS' dS'f) (X : Lie N) (F : TKer N S S') (t : ℝ)
    (s : S) (s' : S') : (F.fluxScale b).frame X dSf dS'f t s s' = F.frame X dS dS' (YMFlow.Lib.Gaussian.cb b * t) s s' := by
  simp only [TKer.frame, hf.pos, hf'.pos, Upsilon_smul, YMFlow.Lib.Gaussian.eval_fluxScale, cb_eq]

theorem tcM_frame_fine (hf : IsFine b dS dSf) (hf' : IsFine b dS' dS'f) (X : Lie N) (F : TKer N S S') (j : ℕ)
    (s : S) (s' : S') : YMFlow.Lib.Taylor.tcM_Scaling j (fun t => (F.fluxScale b).frame X dSf dS'f t s s') =
      YMFlow.Lib.Gaussian.cb b ^ j • YMFlow.Lib.Taylor.tcM_Scaling j (fun t => F.frame X dS dS' t s s') := by
  simp only [frame_fine hf hf']
  exact YMFlow.Lib.Taylor.tcM_comp_mul (YMFlow.Lib.Gaussian.cb b) (fun t => F.frame X dS dS' t s s') j

theorem commMagnetic_fine (hb : 1 ≤ b) (hf : IsFine b dS dSf) (hf' : IsFine b dS' dS'f) {X : Lie N}
    {F : TKer N S S'} (h : F.CommMagnetic X dS dS') : (F.fluxScale b).CommMagnetic X dSf dS'f := by
  intro u _ n s s' α β
  have hb' : (b : ℝ) ≠ 0 := bne0 hb
  have e1 : ∀ (t : ℝ) (p : Dir → ℝ), magPhase X t ((u 0 : ℝ) * ((b : ℝ)⁻¹ • p) 1) =
      magPhase X (YMFlow.Lib.Gaussian.cb b * t) (((coarseZ b u) 0 : ℝ) * p 1) := by
    intro t p
    rw [YMFlow.Lib.Torus.magPhase_eq, YMFlow.Lib.Torus.magPhase_eq]
    congr 1
    simp only [coarseZ, Pi.smul_apply, smul_eq_mul, YMFlow.Lib.Gaussian.cb]
    push_cast
    field_simp
  have e2 : ∀ (t : ℝ) (p : Dir → ℝ), magPhase X t (-((u 0 : ℝ) * ((b : ℝ)⁻¹ • p) 1)) =
      magPhase X (YMFlow.Lib.Gaussian.cb b * t) (-(((coarseZ b u) 0 : ℝ) * p 1)) := by
    intro t p
    rw [YMFlow.Lib.Torus.magPhase_eq, YMFlow.Lib.Torus.magPhase_eq]
    congr 1
    simp only [coarseZ, Pi.smul_apply, smul_eq_mul, YMFlow.Lib.Gaussian.cb]
    push_cast
    field_simp
  simp only [hf.pos, hf'.pos, hf.shift, hf'.shift, e1, e2, YMFlow.Lib.Gaussian.eval_fluxScale]
  rw [YMFlow.Lib.Taylor.taylorCoeff_comp_mul (YMFlow.Lib.Gaussian.cb b) (fun t => (magPhase X t (((coarseZ b u) 0 : ℝ) * dS.pos s 1) *
      F.eval t (dS.shift (coarseZ b u) s) (dS'.shift (coarseZ b u) s') *
      magPhase X t (-(((coarseZ b u) 0 : ℝ) * dS'.pos s' 1))) α β) n,
    h (coarseZ b u) trivial n s s' α β, YMFlow.Lib.Gaussian.fluxScale_apply, Matrix.smul_apply, smul_eq_mul]

theorem commColourX_fluxScale {X : Lie N} {F : TKer N S S'} (h : F.CommColourX X) (b : ℕ) :
    (F.fluxScale b).CommColourX X := by
  intro n s s'
  simp only [YMFlow.Lib.Gaussian.fluxScale_apply, Matrix.mul_smul, Matrix.smul_mul, h n s s']

end YMFlow.Lib.Resolvent
