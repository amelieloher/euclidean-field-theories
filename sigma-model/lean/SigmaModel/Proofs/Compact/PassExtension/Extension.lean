module

public import SigmaModel.Proofs.Compact.PassExtension.Read
public import SigmaModel.Proofs.Compact.PassExtension.Rotation

/-! CompactPassExtension, P2:L1166, L1512, L1769. -/

public section

namespace SigmaModel
open Compact CompactPass

theorem CompactPassExtension.proof : CompactPassExtension.Stmt := by
  intro n hn g φ d hg hL hφ hd cτ cm j₀ M hsize C C₁ c₁ C₂ c₂ _ _ _ _ _
  dsimp only
  intro hA S hS hdom b θ hb hθ hθ'
  let D : RawData g n := {
    φ := φ
    d := d
    A := Allocation.literal g d C (g.aCoeff C₁ c₁ C₂ c₂ d.τ M) (g.bCoeff φ C₂)
    S := S
    M := M
    j₀ := j₀
    legal := hg
    centre := hS
    Hlocal := H_support g hg d C C₁ c₁ C₂ c₂ φ M
    Jlocal := J_support g d C C₁ c₁ C₂ c₂ φ M
  }
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j q V
    let G := g.passGuard φ cτ cm (passRadius M j₀ d.rcut) j q V
    have hG := guard_bounds cτ cm (φ := φ) (passRadius M j₀ d.rcut) j q V
    by_cases h : G = 0
    · change 0 ≤ extendPass G _ ∧ extendPass G _ ≤ 1
      simp [extendPass, h]
    · have hr := D.raw_bounds hn hL hφ hd hA hsize hdom cτ cm b θ hb hθ hθ' j q V h
      change 0 ≤ extendPass G (D.A.pass φ d b θ q V (S V) j) ∧
        extendPass G (D.A.pass φ d b θ q V (S V) j) ≤ 1
      change 0 ≤ G ∧ G ≤ 1 at hG
      change 0 ≤ D.A.pass φ d b θ q V (S V) j ∧
        D.A.pass φ d b θ q V (S V) j ≤ 1 at hr
      unfold extendPass
      constructor <;> nlinarith [mul_nonneg hG.1 hr.1,
        mul_le_mul_of_nonneg_left hr.2 hG.1]
  · exact D.extended_smooth hd hL hφ hsize cτ cm b θ
  · intro j q V hV hq
    simp [Allocation.extendedPass, guard_one cτ cm _ j q V hV hq, extendPass]
  · exact fun j a q V => extended_rotate D hd hsize cτ cm b θ j a q V
  · intro j q q' V V' hq hV
    have hs : g.guardPatch (passRadius M j₀ d.rcut) j ⊆
        ball (g.testCentre j) (10 * (M + j₀ + d.rcut + 1)) := by
      intro Y hY
      have h := guard_subset_ball g hg j _ hY
      rw [mem_ball_iff] at h ⊢
      unfold passRadius at h
      omega
    change extendPass (g.passGuard φ cτ cm _ j q V) (D.A.pass φ d b θ q V (S V) j) =
      extendPass (g.passGuard φ cτ cm _ j q' V') (D.A.pass φ d b θ q' V' (S V') j)
    rw [guard_agree cτ cm (passRadius M j₀ d.rcut) j q q' V V'
      (fun x hx => hq x (hs hx)) (fun Y hY => hV Y (hs hY))]
    exact congrArg _ (D.raw_agree b θ j q q' V V'
      (fun x hx => hq x (hs (D.patch_guard j hx)))
      (fun Y hY => hV Y (hs (D.patch_guard j hY))))

end SigmaModel


