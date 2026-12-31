module

public import SigmaModel.Proofs.Spin.Covariance.LevelTest
public import SigmaModel.Proofs.Spin.Source.RadiusNoise

/-! L3704–L3715. Use the spatial sharp-row bound to instantiate the
prediction remainder and transfer estimates at a physical level. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinPredictionBounds SpinErrorFieldsBounds SpinLinearBounds SpinSource
open scoped ENNReal

/-- A single exponential strength threshold gives enough radius for the
auxiliary torus and enough logarithmic room for the output estimates. -/
theorem covariance_radius_room (L : ℕ) (b : ℝ) (hb : 1 < b)
    (h : Real.exp ((L:ℝ)+1) ≤ b) :
    1 ≤ Real.log b ∧ L ≤ spinRadius 1 b := by
  have hl := (Real.le_log_iff_exp_le (by linarith : 0 < b)).2 h
  have hlog : 1 ≤ Real.log b := by linarith only [hl,Nat.cast_nonneg (α := ℝ) L]
  have hp : Real.log b ≤ Real.log b^10 := by
    simpa using pow_le_pow_right₀ hlog (by decide : 1 ≤ 10)
  refine ⟨hlog,?_⟩
  exact_mod_cast (show (L:ℝ) ≤ spinRadius 1 b by
    linarith only [hl,hp,radius_log_lower b])

/-- An injective projection on the enlarged square is injective on the
prediction square as well. -/
theorem smaller_window_injective {G : Type} [AddCommGroup G] (T : Periods G)
    (o : Lattice) (r s : ℕ) (hr : r ≤ s)
    (h : Set.InjOn T.proj (spinWindow o s)) :
    Set.InjOn T.proj (spinWindow o r) := by
  apply h.mono
  intro y hy
  simp only [Finset.mem_coe,spinWindow,Fintype.mem_piFinset,Finset.mem_Icc] at hy ⊢
  intro d
  have hd := hy d
  omega

/-- Turn the common uniform row bounds and the lifted moment estimates into
the data for a single covariance test. -/
theorem prediction_test_at_level {L n i j d : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β M Cd rate A' : ℝ}
    {C : ℕ → Lattice → Lattice → ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n}
    (H : StepCovarianceTransfer X g b β D Cd rate M)
    (hCd : 0 ≤ Cd) (hrate : 0 ≤ rate) (hσ : 0 < D.σ)
    (Dpred : SpinPredictionData n 1 g b 0)
    (ht : SpinPredictionTests C B j A' d Dpred)
    (hm : SpinPredictionMoments C B j β 2 M A' X Dpred) (hi : i ≤ j) (x : Lattice)
    (hn : 2 ≤ n) (hb : 1 < b i) (hM : 2 ≤ M)
    (A Q Cv T₀ η R Ch Qsharp : ℝ) (hA : 1 ≤ A) (hA' : A' ≤ A) (hQ : A ≤ Q)
    (hCv : 0 ≤ Cv) (hT : 0 ≤ T₀) (hη : 0 < η) (hCh : 0 ≤ Ch)
    (hQsharp : Ch*Qsharp ≤ Q)
    (Hcomp : ∀ {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ),
      (∑ u, |p u|) ≤ 1+2*R →
      SpinCOne (spinLinear (n := n) 1 p) ∧
        (∀ q : Config I n, ‖spinLinear 1 p (ambientConfig q)‖ ≤ 1) ∧
        ∀ q u, spinSiteDeriv (spinLinear (n := n) 1 p) q u ≤ ENNReal.ofReal (Ch*|p u|))
    (Hsharp : ∀ {S : Finset Lattice} (z : S) (r : ℝ) (p : Lattice → ℝ),
      StarLe η z.1 p R → HasSum p 1 → ∀ y : S,
      |spinSharp z r p y| ≤ Qsharp*spinDecay (euclNorm (y.1-z.1)))
    (hμ : IsProbabilityMeasure (X.locMarginal (n := n) g b β i))
    (hconv : ∀ x y, ∑ v, spinDecay ((X.per i).dist x v)*spinDecay ((X.per i).dist v y) ≤
        Cv*spinDecay ((X.per i).dist x y)) :
    let o := ancestor g 0 x i
    let S := spinPredWindow g b 0 i x
    let z : S := ⟨o,spinWindow_centre _ _⟩
    let S₀ := spinWindow o (spinRadius 1 (b i))
    let z₀ : S₀ := ⟨o,spinWindow_centre _ _⟩
    let p := predChain g C 0 i x
    let μ := X.locMarginal (n := n) g b β i
    let ν := μ.map (spinRestrict (X.per i) S₀)
    let σ := 1+Real.log (B i)
    StarLe η o p R → HasSum p 1 →
    Set.InjOn (X.per i).proj S₀ → 0 ≤ σ →
    Integrable (fun q => (spinSize z₀ (b i) 1 q).toReal^6) ν ∧
    (∫ q, (spinSize z₀ (b i) 1 q).toReal^6 ∂ν) ≤ T₀ ∧
    ν {q | ¬ spinGood (b i) (1/2) q} ≤ ENNReal.ofReal ((b i)^(-M)) →
    (∀ y : S₀, σ^d*(b i)^(-2:ℝ) ≤ (1+euclNorm (y.1-o))⁻¹^2) →
    Nonempty (CovarianceLevelTest (i := i) X g b β S o A
      (4*A*T₀+(Fintype.card (Fin 1 → Fin n) : ℝ)^2*A+A)
      (Cd*Q*Cv) (Cd*(A+Q)) M (Dpred.test i x) (spinPredLinear 1 g C b 0 i x z)) := by
  classical
  intro o S z S₀ z₀ p μ ν σ hrow hmass hinj hσ₀ hmoment hcut
  obtain ⟨hG,hGB,hGd⟩ := Hcomp (spinSharp z (spinRadius 1 (b (0+i))) p)
    (sharp_abs z hη hrow hmass)
  have hGd' (v : Config S n) (y : S) :
      spinSiteDeriv (spinPredLinear (n := n) 1 g C b 0 i x z) v y ≤
        ENNReal.ofReal (Q*spinDecay (euclNorm (y.1-o))) := by
    refine (hGd v y).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ Ch*(Qsharp*spinDecay (euclNorm (y.1-o))) :=
        mul_le_mul_of_nonneg_left (Hsharp z _ p hrow hmass y) hCh
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hQsharp (decay_nonneg (ObsTorus.euclNorm_nonneg _))
  have hs : S = S₀ := by simp only [S,S₀,spinPredWindow,Nat.zero_add,o]
  have hh := window_moment_transport (X.per i) S₀ S (b i) μ z₀ z hs.symm rfl T₀ M hmoment
  have hinj' : Set.InjOn (X.per i).proj S := by rw [hs]; exact hinj
  exact prediction_covariance_test H hCd hrate hσ Dpred ht hm hi x hn hb hM
    A Q Cv T₀ hA hA' hQ hCv hT hμ hconv hinj' hσ₀ hG hGB hGd'
    hh.1 hh.2.1 hh.2.2 (fun y => hcut ⟨y.1,hs ▸ y.2⟩)

end SigmaModel.SpinCovarianceProof
