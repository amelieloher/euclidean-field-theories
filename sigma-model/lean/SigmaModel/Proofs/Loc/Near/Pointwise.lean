module

public import SigmaModel.Proofs.Loc.Near.CubeEstimate
import Mathlib.Tactic.Linarith

/-! Assembly of the cube and restoration estimates for `LocDerivativeNear` (L3002–L3008). -/

public section

namespace SigmaModel.LocNear

open Classical

variable {G : Type} [Fintype G] {n : ℕ}

theorem word_smooth_of_extension (w : LocWord G n) (q : Config G n)
    (hw : w.IsUnit) (S : Finset G) (hS : ∀ a ∈ w, a.1 ∈ S)
    (F : Config G n → ℝ) (f : (G → Amb n) → ℝ) (c : ℝ)
    (hf : ContDiffAt ℝ w.length f (Bg.ambientConfig q))
    (he : ∀ p, (∀ x ∉ S, p x = q x) → F p = f (Bg.ambientConfig p) + c) :
    ContDiffAt ℝ w.length (fun t => F (locSpinFlow w t q)) 0 := by
  let ψ := fun t => Bg.ambientConfig (locSpinFlow w t q)
  have hψ : ContDiff ℝ w.length ψ := by
    simp only [ψ, spin_flow_ambient w hw]
    exact (smooth_ambient_flow w w.length).comp (contDiff_id.prodMk contDiff_const)
  have hzero : ψ 0 = Bg.ambientConfig q := zero_ambient_flow w hw q
  have hf' : ContDiffAt ℝ w.length f (ψ 0) := hzero ▸ hf
  have hEq (t : Fin w.length → ℝ) : F (locSpinFlow w t q) = f (ψ t) + c :=
    he _ (flow_fixed_outside w q hw S hS t)
  rw [show (fun t => F (locSpinFlow w t q)) = (fun t => f (ψ t) + c) from funext hEq]
  exact (hf'.comp 0 hψ.contDiffAt).add contDiffAt_const

theorem residual_word
    (U E₀ E₁ : Config G n → ℝ) (q : Config G n) (S : Finset G)
    (ε u t B err e₀ e₁ : ℝ) (ht : 0 < t) (hB : 0 ≤ B) (ht' : 14 * t ≤ ε * u / 8)
    (w : LocWord G n) (hl : 1 ≤ w.length) (hl7 : w.length ≤ 7)
    (hw : w.IsUnit) (hS : ∀ a ∈ w, a.1 ∈ S)
    (hU : ∃ f : (G → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ p, U p = f (Bg.ambientConfig p))
    (hE : ∀ r : Bool, ∀ p, LocRegionNear q p ε u →
      ∃ f : (G → Amb n) → ℝ, ∃ c : ℝ, ContDiffAt ℝ 8 f (Bg.ambientConfig p) ∧
        ∀ v, (∀ x ∉ S, v x = p x) →
          (if r then E₁ v else E₀ v) = f (Bg.ambientConfig v) + c)
    (hder : ∀ p, LocRegionNear q p ε u → ∀ w' : LocWord G n,
      w'.length = w.length + 1 → w'.IsUnit → (∀ a ∈ w', a.1 ∈ S) →
      |locWordDeriv w' U p| + |locWordDeriv w' E₀ p| ≤ B)
    (hval : ∀ p, LocRegionNear q p ε u → (∀ x ∉ S, p x = q x) →
      |(U p + E₀ p) - (U q + E₀ q)| ≤ err)
    (hq : LocRegionNear q q ε u)
    (herr : w.length * B * t + 2 ^ w.length * err / t ^ w.length ≤ e₀)
    (hrest : |locWordDeriv w E₁ q - locWordDeriv w E₀ q| ≤ e₁) (he : 0 ≤ e₁) :
    ∀ r : Bool, |locWordDeriv w (fun p => U p + (if r then E₁ p else E₀ p)) q| ≤ e₀ + e₁ := by
  obtain ⟨f, hf, hUf⟩ := hU
  have hu (v : LocWord G n) (hv : v.IsUnit) (hV : ∀ a ∈ v, a.1 ∈ S) (p : Config G n) :
      ContDiffAt ℝ v.length (fun t => U (locSpinFlow v t p)) 0 :=
    word_smooth_of_extension v p hv S hV U f 0 (hf.contDiffAt.of_le (by simp))
      (fun q _ => by rw [hUf, add_zero])
  have hEs (r : Bool) (v : LocWord G n) (hv8 : v.length ≤ 8) (hv : v.IsUnit)
      (hV : ∀ a ∈ v, a.1 ∈ S) (p : Config G n) (hp : LocRegionNear q p ε u) :
      ContDiffAt ℝ v.length (fun t => (if r then E₁ else E₀) (locSpinFlow v t p)) 0 := by
    obtain ⟨g, c, hg, hEg⟩ := hE r p hp
    refine word_smooth_of_extension v p hv S hV _ g c
      (hg.of_le (by exact_mod_cast hv8)) fun a ha => ?_
    cases r <;> simpa using hEg a ha
  let F : Config G n → ℝ := fun p => U p + E₀ p
  have hFrozen : |locWordDeriv w F q| ≤ e₀ := by
    refine (good_cube_estimate ε u t B err ht hB ht' F q S w hl hl7 hw hS ?_ ?_ hval).trans herr
    · intro p hp hs
      obtain ⟨g, c, hg, hEg⟩ := hE false p hp
      refine ⟨fun v => f v + (g v + c), ?_, fun v hv => ?_⟩
      · have hn : w.length + 1 ≤ 8 := by omega
        exact (hf.contDiffAt.of_le (by simp)).add
          ((hg.of_le (by exact_mod_cast hn)).add contDiffAt_const)
      · change f _ + (g _ + c) = U v + E₀ v
        rw [hUf]
        congr 1
        exact (hEg v (fun x hx => (hv x hx).trans (hs x hx).symm)).symm
    · intro p hp _ v hlv hv hV
      have h₀ : ContDiffAt ℝ v.length (fun t => E₀ (locSpinFlow v t p)) 0 :=
        hEs false v (by omega) hv hV p hp
      change |locWordDeriv v (fun a => U a + E₀ a) p| ≤ B
      rw [word_add v p U E₀ (hu v hv hV p) h₀]
      exact (abs_add_le _ _).trans (hder p hp v hlv hv hV)
  intro r
  cases r
  · exact hFrozen.trans (le_add_of_nonneg_right he)
  · have h₀ : ContDiffAt ℝ w.length (fun t => E₀ (locSpinFlow w t q)) 0 :=
      hEs false w (by omega) hw hS q hq
    have h₁ : ContDiffAt ℝ w.length (fun t => E₁ (locSpinFlow w t q)) 0 :=
      hEs true w (by omega) hw hS q hq
    have hh : locWordDeriv w (fun p => U p + E₁ p) q =
        locWordDeriv w F q + (locWordDeriv w E₁ q - locWordDeriv w E₀ q) := by
      dsimp only [F]
      rw [word_add w q U E₁ (hu w hw hS q) h₁, word_add w q U E₀ (hu w hw hS q) h₀]
      abel
    change |locWordDeriv w (fun p => U p + E₁ p) q| ≤ e₀ + e₁
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add hFrozen hrest)

end SigmaModel.LocNear
