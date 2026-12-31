module

public import SigmaModel.Proofs.Spin.Contraction.SourceValues
public import SigmaModel.Proofs.Spin.Contraction.GoodSource

/-!
# A single source extension with all required estimates
L3406–L3416 and L3451–L3456. The same cutoff test provides the global
derivative envelope, the full value bound and the longitudinal value bound.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped Topology ENNReal

/-- The source extension and both estimates use one uniform constant. -/
theorem uniform_source_bounds (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ (C b₀ : ℝ) (k : ℕ), 0 < C ∧ 1 < b₀ ∧
      ∀ b : ℝ, b₀ ≤ b → ∀ o : Lattice, let S := spinWindow o (spinRadius 1 b)
      ∀ x : S, x.1 = o → ∀ f : (S → Amb n) → Tensor n l,
      SpinTestNear b f → SpinEquivariant f → (∀ e : Sph n, f (fun _ => e) = 0) →
      let N := (spinSemi x b J 6 f).toReal
      let N₁ := (spinSemi x b J 10 (spinParallel x f)).toReal
      ∃ F : (S → Amb n) → Tensor n l, ContDiff ℝ 1 F ∧ SpinEquivariant F ∧
        (∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)]
          fun z => spinChordCutoff (descendingCutoff 1 2) b z • f z) ∧
        ∀ q : Config S n,
          ‖F (ambientConfig q)‖ ≤ C * N * (spinSize x b J q).toReal ^ 7 ∧
          |inner ℝ (F (ambientConfig q)) (harmonic l (q x : Amb n))| ≤
            C * N₁ * (spinSize x b J q).toReal ^ 11 ∧
          ENNReal.ofReal ‖F (ambientConfig q)‖ + ENNReal.ofReal (spinNoise b) *
            ∑ y, spinSiteDeriv F q y ≤
              ENNReal.ofReal (C * (1 + Real.log b) ^ k) * ENNReal.ofReal N := by
  obtain ⟨C₀, b₀, k, hC₀, hb₀, hExt⟩ := cutoff_extension n l 6 hn hl J hJ
  obtain ⟨C₁, b₁, hC₁, hb₁, hval⟩ := cutoff_value_bound 6 J hJ
  obtain ⟨C₂, b₂, hC₂, hb₂, hpar⟩ := cutoff_value_bound 10 J hJ
  let C := max C₀ (max C₁ C₂)
  let bmin := max b₀ (max b₁ b₂)
  have hbmin : 1 < bmin := hb₀.trans_le (le_max_left _ _)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, bmin, k, hC, hbmin, ?_⟩
  intro b hb o S x hx f hf heq hz N N₁
  obtain ⟨F, hF, hFext, hsite⟩ := hExt b ((le_max_left _ _).trans hb) o x hx f hf heq hz
  have hp := spinParallel_near (l := l) (n := n) (by omega : 2 ≤ n) x f hf
  have hpz (e : Sph n) : spinParallel x f (fun _ => e) = 0 := by
    unfold spinParallel
    rw [hz]
    simp
  have hN := seminorm_ne_top x b J 6 f hf
  refine ⟨F, hF, cutoff_source_equivariant b f F heq hFext, hFext, fun q => ?_⟩
  have hEq := (hFext q).eq_of_nhds
  change F (ambientConfig q) = spinChordCutoff (descendingCutoff 1 2) b
    (ambientConfig q) • f (ambientConfig q) at hEq
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    have H := hval n b ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
      o x hx f hf hz q
    refine H.trans ?_
    have hle : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      _ = C₁ * ((spinSize x b J q).toReal ^ 7 * N) := by
        change C₁ * (spinSize x b J q).toReal ^ 7 * N = _
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  · rw [hEq, real_inner_smul_left]
    have H := hpar n b ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
      o x hx (spinParallel x f) hp hpz q
    change |spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) *
      spinParallel x f (ambientConfig q)| ≤ _
    rw [← Real.norm_eq_abs]
    refine H.trans ?_
    have hle : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc
      _ = C₂ * ((spinSize x b J q).toReal ^ 11 * N₁) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  · rw [ENNReal.ofReal_toReal hN]
    refine (hsite q).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hlog := Real.log_nonneg (hbmin.trans_le hb).le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end SigmaModel.SpinContraction
