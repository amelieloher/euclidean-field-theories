module

public import Phi44.Proofs.S1314.TwoGrad.ProfileInsertion
import Phi44.Proofs.S1314.TwoGrad.TaperedProfiles

/-!
# A tapered profile family with its field norm estimate

For width (u²ℓⱼ), the squared error from replacing the
sharp spin profile by the tapered one is at most
(257u²) times the squared norm of the coefficients.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Construct the profile and cutoff and retain both estimates
from lines 5275–5277. -/
public theorem tapered_family_norm_le (C : ObservationChain) (hb : Odd C.b)
    (j : ℕ) (hj : j ≤ C.M) (hN : 1 < C.side j) (u : ℝ)
    (hw : 1 ≤ u ^ 2 * (C.b : ℝ)^j) :
    let s := (C.b : ℝ)^j
    let w := u ^ 2 * s
    ∃ B : TaperData (C.side 0) (TorusSite (C.side j)) s w,
      ∀ (μ : Measure (TorusField (C.side 0)))
        (θ : TorusField (C.side 0) → TorusSite (C.side j) → ℂ),
        (∀ y, MemLp (fun φ => θ φ y) 2 μ) →
        let V (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) := ∑ y, (B.profile y x : ℂ) * θ φ y
        let V₀ (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
          ∑ y, (C.spinBlockSum j hj y x : ℂ) * θ φ y
        (∀ x, MemLp (fun φ => V φ x) 2 μ) ∧ (∀ x, MemLp (fun φ => V₀ φ x) 2 μ) ∧
        (sqNormField μ V).toReal ≤ (sqNormField μ θ).toReal ∧
        (sqNormField μ (V - V₀)).toReal ≤ 257 * u ^ 2 * (sqNormField μ θ).toReal := by
  intro s w
  obtain ⟨p,χ,hp,hpn,hpg,hχ₁,hχr,hχd,hps,hχl,hNorm⟩ := spin_tapered_profiles C hb j hj hN w hw
  have hp' (y x) : 0 ≤ p y x ∧ p y x ≤ (s ^ 2)⁻¹ := by
    simpa only [s, ← pow_mul, mul_comm j] using hp y x
  let B : TaperData (C.side 0) (TorusSite (C.side j)) s w := ⟨p,χ,hp',hpn,hpg,hχ₁,hχr,hχd,hps,hχl⟩
  refine ⟨B,?_⟩
  intro μ θ hθ V V₀
  have h := hNorm μ θ hθ
  have hs : 0 < s := pow_pos (by exact_mod_cast C.b_pos) _
  have he : (256 * w + 1) / s ≤ 257 * u ^ 2 := by
    rw [div_le_iff₀ hs]
    change 256 * (u ^ 2 * s) + 1 ≤ _
    linarith only [hw]
  exact ⟨(fun x => memLp_finsetSum _ fun y _ => (hθ y).const_mul (p y x : ℂ)),
    (fun x => memLp_finsetSum _ fun y _ => (hθ y).const_mul (C.spinBlockSum j hj y x : ℂ)),
    h.1, h.2.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)⟩

/-- Tapered profiles have at most one nonzero entry per spin site. -/
public theorem TaperData.profile_disjoint {L : ℕ} [NeZero L] {Y : Type*} {s w : ℝ}
    (B : TaperData L Y s w) (y z : Y) (hyz : y ≠ z) (x : TorusSite L) :
    B.profile y x = 0 ∨ B.profile z x = 0 := by
  by_contra! h
  have hy := B.cutoff_one y x h.1
  have hz := B.cutoff_one z x h.2
  rcases B.cutoff_disjoint y z hyz x with hy' | hz' <;> linarith

end Phi44.Proofs.TwoGrad
