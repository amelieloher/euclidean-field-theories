module

public import SigmaModel.Proofs.Euclid.Weighted.Approximation
public import SigmaModel.Statements.Euclid.Inverse

/-! Simultaneously dominated smooth core approximants, P2:L2491 and L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {b γ : ℝ} {W : EuclidCoords ι d → ℝ}

omit [DecidableEq ι] in
theorem compact_coord_poly {v : EuclidCoords ι d → EuclidTensor ι d j}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (hc : HasCompactSupport v)
    (A : EuclidIndex ι d j) : Bg.HasPolynomialJets (fun z => v z A) :=
  compact_polynomialJets (contDiff_pi.mp hv A)
    (hc.comp_left (g := fun t : EuclidTensor ι d j => t A) rfl)

/-- Bundles the coordinatewise a.e. convergence and L² domination supplied by the core. -/
structure CoreSequence (μ : Measure (EuclidCoords ι d))
    (u : EuclidCoords ι d → EuclidTensor ι d j)
    (du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ) where
  v : ℕ → EuclidCoords ι d → EuclidTensor ι d j
  smooth : ∀ n, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n)
  compact : ∀ n, HasCompactSupport (v n)
  bound : EuclidIndex ι d j → EuclidCoords ι d → ℝ
  dbound : EuclidIndex ι d j → EuclidCoord ι d → EuclidCoords ι d → ℝ
  boundLp : ∀ A, MemLp (bound A) 2 μ
  dboundLp : ∀ A c, MemLp (dbound A c) 2 μ
  convergence : ∀ᵐ z ∂μ, ∀ A,
    (∀ n, |v n z A| ≤ bound A z) ∧ 0 ≤ bound A z ∧
      Tendsto (fun n => v n z A) atTop (𝓝 (u z A))
  dconvergence : ∀ᵐ z ∂μ, ∀ A c,
    (∀ n, |Bg.coordDeriv c (fun t => v n t A) z| ≤ dbound A c z) ∧
      0 ≤ dbound A c z ∧
      Tendsto (fun n => Bg.coordDeriv c (fun t => v n t A) z) atTop (𝓝 (du z A c))

theorem coreSequence (hc : EuclidSobolevCore.Stmt) (hn : EuclidNormalize.Stmt)
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {u : EuclidCoords ι d → EuclidTensor ι d j}
    {du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ}
    (hu : EuclidWeakJet b W u du) :
    Nonempty (CoreSequence (euclidLaw b W) u du) := by
  let μ := euclidLaw b W
  have hpoly (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      MemLp g 2 μ := by
    simpa only [ENNReal.coe_ofNat] using (hn d γ b W hb hW).2.2.2 g hg 2
  choose v hv hc' herr using fun n : ℕ => hc d j γ b W hb hW u du hu
    ((1 / 2 : ℝ)^n) (by positivity)
  have hvp (n : ℕ) (A : EuclidIndex ι d j) := compact_coord_poly (hv n) (hc' n) A
  have hvl (n : ℕ) (A : EuclidIndex ι d j) := hpoly _ (hvp n A)
  have hvd (n : ℕ) (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :=
    hpoly _ ((Bg.HasPolynomialJetsAlgebra.proof _ _ (hvp n A) (hvp n A)).2.2.2.2 c)
  have hnon {g : EuclidCoords ι d → ℝ} : 0 ≤ euclidLp μ 2 g := ENNReal.toReal_nonneg
  have help {g : EuclidCoords ι d → ℝ} (hg : MemLp g 2 μ) (n : ℕ)
      (h : euclidLp μ 2 g ≤ (1 / 2 : ℝ)^n) :
      eLpNorm g 2 μ ≤ (1 / 2 : ℝ≥0∞)^n := by
    apply (ENNReal.toReal_le_toReal hg.eLpNorm_ne_top
      (by simp : (1 / 2 : ℝ≥0∞)^n ≠ ∞)).mp
    simpa [euclidLp, ENNReal.toReal_pow, ENNReal.toReal_div] using h
  have he (A : EuclidIndex ι d j) (n : ℕ) :
      eLpNorm (fun z => u z A - v n z A) 2 μ ≤ (1 / 2 : ℝ≥0∞)^n := by
    apply help ((hu.1 A).sub (hvl n A)) n
    exact (single_le_sum (f := fun A => euclidLp μ 2 (fun z => u z A - v n z A))
      (fun _ _ => hnon) (mem_univ A)).trans
        ((le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnon)).trans
          (herr n).le)
  have hed (A : EuclidIndex ι d j) (c : EuclidCoord ι d) (n : ℕ) :
      eLpNorm (fun z => du z A c - Bg.coordDeriv c (fun t => v n t A) z) 2 μ ≤
        (1 / 2 : ℝ≥0∞)^n := by
    apply help ((hu.2.1 A c).sub (hvd n A c)) n
    have h1 := single_le_sum (f := fun c => euclidLp μ 2
      (fun z => du z A c - Bg.coordDeriv c (fun t => v n t A) z))
      (fun _ _ => hnon) (mem_univ c)
    have h2 := single_le_sum (f := fun A => ∑ c, euclidLp μ 2
      (fun z => du z A c - Bg.coordDeriv c (fun t => v n t A) z))
      (fun _ _ => sum_nonneg fun _ _ => hnon) (mem_univ A)
    exact h1.trans (h2.trans ((le_add_of_nonneg_left (sum_nonneg fun _ _ => hnon)).trans
      (herr n).le))
  choose G hG hGa using fun A => dominated_approximation (hu.1 A) (fun n => hvl n A) (he A)
  choose H hH hHa using fun A c =>
    dominated_approximation (hu.2.1 A c) (fun n => hvd n A c) (hed A c)
  exact ⟨⟨v, hv, hc', G, H, hG, hH, ae_all_iff.mpr hGa,
    ae_all_iff.mpr fun A => ae_all_iff.mpr (hHa A)⟩⟩

end
end SigmaModel.EuclidWeighted
