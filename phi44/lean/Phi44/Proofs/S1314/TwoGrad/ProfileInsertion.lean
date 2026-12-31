module

public import Phi44.Statements.S1314.Columns
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.ProfileResolvent
import Phi44.Proofs.S1314.TwoGrad.LocalizedCorrectors
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Insertion of the correctors in the tapered spin profiles

At the three lengths in Steps 4–5, each local resolvent has
the same two types of error. Summing with disjoint cutoffs
gives the pairing and divergence estimates together.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad


/-- Profile geometry for the application of the localized
form estimates at lines 5285–5299. -/
public structure TaperData (L : ℕ) [NeZero L] (I : Type*) (s w : ℝ) where
  profile : I → TorusSite L → ℝ
  cutoff : I → TorusSite L → ℝ
  profile_range : ∀ y x, 0 ≤ profile y x ∧ profile y x ≤ (s ^ 2)⁻¹
  profile_norm : ∀ y, normSqSites (profile y) ≤ 1
  profile_grad : ∀ y, gradSqSites (profile y) ≤ 192 / (s * w)
  cutoff_one : ∀ y x, profile y x ≠ 0 → cutoff y x = 1
  cutoff_range : ∀ y x, cutoff y x ∈ Set.Icc (0 : ℝ) 1
  cutoff_disjoint : ∀ y z, y ≠ z → ∀ x, cutoff y x = 0 ∨ cutoff z x = 0
  profile_sep : ∀ y z, y ≠ z → ∀ x i, profile y x = 0 ∨ profile z (x + unitSite i) = 0
  cutoff_lip : ∀ y x i, |cutoff y (x + unitSite i) - cutoff y x| ≤ w⁻¹

/-- For well-separated tori scales, inserting the two correctors
gives the two bounds in Steps 4–5, with the local errors explicit. -/
public theorem tapered_corrector_insertion (hCol : Corrector.Stmt)
    (hField : CorrectorRandomField.Stmt) (hH : HResolventExistsUnique.Stmt)
    (hOne : OneFormIdentity.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g → ∀ (T : TunedFlow D g) (M : ℕ),
      1 ≤ M → 3 ≤ D.side M →
      let L := D.side M
      let μ := T.gibbs M
      HasGibbsDensity (gibbsEnergy L (T.lam M) g) →
      ∀ (l n p j : ℕ), l ≤ n → n ≤ p → p ≤ j → j ≤ M →
      2 * D.ell n ^ 2 ≤ D.ell p ^ 2 →
      ∀ (N₁ N₂ N₃ : TorusField L → TorusSite L → ℂ) (U₁ U₂ U₃ : TorusSite L → TorusField L → TorusSite L → ℂ),
      IsCorrector μ (T.lam M) g (D.ell l) N₁ U₁ →
      IsCorrector μ (T.lam M) g (D.ell n) N₂ U₂ →
      IsCorrector μ (T.lam M) g (D.ell p) N₃ U₃ →
      ∀ (m₁ m₂ m₃ a u : ℝ), 0 ≤ a → 0 < u → u ≤ 1 →
      (∀ x, (∫ φ, N₁ φ x ∂μ) = (m₁ : ℂ)) →
      (∀ x, (∫ φ, N₂ φ x ∂μ) = (m₂ : ℂ)) →
      (∀ x, (∫ φ, N₃ φ x ∂μ) = (m₃ : ℂ)) →
      let w := u ^ 2 * D.ell j
      ∀ (S : TaperData L (TorusSite (D.levSide M j)) (D.ell j) w)
        (θ : TorusSite (D.levSide M j) → TorusField L → ℝ),
      (∀ y, Differentiable ℝ (θ y)) → (∀ y φ, |θ y φ| ≤ a) →
      (∀ y φ, ∑ x, partialAt (θ y) x φ ^ 2 ≤ (a / D.ell j)^2) →
      ∀ (F : TorusField L → TorusSite L → ℂ) (GF : TorusSite L → TorusField L → TorusSite L → ℂ), HVecDomain μ F GF →
      let V (φ : TorusField L) (x : TorusSite L) := ∑ y, ((θ y φ * S.profile y x : ℝ) : ℂ)
      let NV (φ : TorusField L) (x : TorusSite L) := N₂ φ x * V φ x
      let NV' (φ : TorusField L) (x : TorusSite L) := N₁ φ x * V φ x
      let e := fun q => (30 * a / u) * (D.ell q / D.ell j)
      let d := fun q : ℕ => C * a ^ 2 * (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - q)))
      let card := (Fintype.card (TorusSite (D.levSide M j)) : ℝ)
      ‖l2InnerField μ (V - NV) F‖ ≤
        D.ell n * Real.sqrt (sqNormField μ V).toReal *
          Real.sqrt (2 * (hForm μ (T.lam M) g F GF F GF).re +
            24 * w⁻¹ ^ 2 * (sqNormField μ F).toReal) +
        Real.sqrt (card * (e n)^2) * Real.sqrt (sqNormField μ F).toReal ∧
      ∃ U, HVecDomain μ NV U ∧
        D.ell n ^ 2 * (sqNorm μ (spinDivergence (T.lam M) g NV U)).toReal +
          (sqNormField μ (NV' - NV)).toReal ≤
        8 * (m₁ - m₃) * (sqNormField μ V).toReal +
          card * (8 * ((a * e l + d l) + (a * e p + d p)) + 4 * ((e l)^2 + (e n)^2)) := by
  refine MobilityAux.tunedEventually_mono ?_ (tapered_profile_resolvent hCol hField hH hOne)
  intro D hD
  obtain ⟨C,hC,h⟩ := hD 1 zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with g h
  intro hg T M hM hL L μ hDen l n p j hln hnp hpj hj hnpt
    N₁ N₂ N₃ U₁ U₂ U₃ h₁ h₂ h₃ m₁ m₂ m₃ a u ha hu hu₁ hm₁ hm₂ hm₃ w S θ hθ hA hG F GF hF
    V NV NV' e d card
  let I := TorusSite (D.levSide M j)
  let v (y : I) (φ : TorusField L) (x : TorusSite L) := ((θ y φ * S.profile y x : ℝ) : ℂ)
  have hProb : IsProbabilityMeasure (T.gibbs M) := hDen.isProbabilityMeasure
  have hb₀ : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hmono : Monotone D.ell := pow_right_mono₀ hb₁
  have hres (q : ℕ) (hq : q ≤ j) (N : TorusField L → TorusSite L → ℂ) (U : TorusSite L → TorusField L → TorusSite L → ℂ) (m : ℝ)
      (hN : IsCorrector μ (T.lam M) g (D.ell q) N U) (hm : ∀ x, (∫ φ, N φ x ∂μ) = (m : ℂ)) (y : I) :=
    h hg T M hM hL q j hq hj (one_le_pow₀ hb₁) (hmono hq) N U hN m hm a u ha hu hu₁
      (θ y) (hθ y) (hA y) (hG y) (S.profile y) (S.profile_norm y) (S.profile_grad y)
  choose P₁ G₁ J₁ P₁ok J₁ok E₁ _ D₁ using hres l (hln.trans (hnp.trans hpj)) N₁ U₁ m₁ h₁ hm₁
  choose P₂ G₂ J₂ P₂ok J₂ok E₂ _ _ using hres n (hnp.trans hpj) N₂ U₂ m₂ h₂ hm₂
  choose P₃ G₃ J₃ P₃ok _ _ _ D₃ using hres p hpj N₃ U₃ m₃ h₃ hm₃
  let support (y : I) := {x : TorusSite L | S.profile y x ≠ 0}
  have hDisj (y z : I) (hyz : y ≠ z) (x : TorusSite L) (hx : x ∈ support y) :
      x ∉ support z ∧ ∀ k : Fin 4, x + unitSite k ∉ support z := by
    have hc := S.cutoff_one y x hx
    refine ⟨?_,fun k hzk => ?_⟩
    · intro hz
      have hh := S.cutoff_one z x hz
      rcases S.cutoff_disjoint y z hyz x with h' | h' <;> linarith
    · exact (S.profile_sep y z hyz x k).elim hx hzk
  have hz (y : I) (x : TorusSite L) (hx : x ∉ support y) (φ : TorusField L) : v y φ x = 0 := by
    have he : S.profile y x = 0 := not_not.mp hx
    simp [v,he]
  have hw : 0 ≤ w⁻¹ := inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (pow_nonneg hb₀.le _))
  have hs : D.ell l ^ 2 ≤ D.ell n ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hb₀.le _) (hmono hln) _
  exact localized_correctors_le hOne hH (T.lam M) g (D.ell l) (D.ell n) (D.ell p)
    hg (pow_pos hb₀ _) hs hnpt hDen F GF hF N₁ N₂ v S.cutoff w⁻¹ hw S.cutoff_range
    S.cutoff_disjoint (fun y x hx => hz y x (fun h => hx (S.cutoff_one y x h))) S.cutoff_lip
    support hDisj hz P₁ P₂ P₃ G₁ G₂ G₃ J₁ J₂ P₁ok P₂ok P₃ok m₁ m₃ ((e l)^2)
    ((e n)^2) (a * e l + d l) (a * e p + d p) J₁ok J₂ok E₁ E₂ D₁ D₃

end Phi44.Proofs.TwoGrad
