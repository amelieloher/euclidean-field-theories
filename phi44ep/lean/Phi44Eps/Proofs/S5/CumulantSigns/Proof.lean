module

public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.S5.CumulantSigns.Induction
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Signs of the cumulants

The Ising induction gives the sign and comparison at unit spin size.
Rescaling treats every positive Ising spin size. For finite quartic coupling,
multilinearity makes the block-spin cumulant a nonnegative sum of Ising
cumulants, and convergence of the moments gives the two conclusions of
Theorem 5.4 (paper lines 851–906).
-/

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CumulantSigns

open Signs OneSite

variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

omit [DecidableEq X] [Fintype X] in
private theorem signed_reindex (μ : Measure (X → ℝ)) (x : ι → X) :
    signedCumulant μ (fun i : Fin (Fintype.card ι) => x ((Fintype.equivFin ι).symm i)) = signedCumulant μ x := by
  rw [signedCumulant, signedCumulant, Fintype.card_fin,
    (jointCumulantReindex _ μ ι _ (Fintype.equivFin ι).symm (fun i φ => φ (x i))).2]

private theorem psi_jet_signed (J : Matrix X X ℝ) {n : ℕ} (he : Even n) (hn : 0 < n) (x : Fin n → X) :
    jet (List.ofFn fun i => basis (x i)).reverse (psi J) 0 =
      (signedCumulant (ferroLaw ⊤ 1 J 0) x : ℂ) := by
  obtain ⟨k, hk⟩ := he
  have hk₀ : 0 < k := by omega
  have hI : -Complex.I ^ n = (( (-1 : ℝ) ^ (n / 2 - 1) : ℝ) : ℂ) := by
    have e : Complex.I ^ n = (( (-1 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, show n = 2 * k by omega, pow_mul, Complex.I_sq]
    rw [e, ← Complex.ofReal_neg, show n / 2 - 1 = k - 1 by omega]
    congr 1
    calc
      -(-1 : ℝ) ^ k = -(-1 : ℝ) ^ (k - 1 + 1) := by rw [Nat.sub_add_cancel hk₀]
      _ = (-1 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
  rw [psi_jet J 0 hn, hI, ← Complex.ofReal_mul, signedCumulant, Fintype.card_fin]

private theorem ising_unit {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x : ι → X)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι) :
    0 ≤ signedCumulant (ferroLaw ⊤ 1 J 0) x ∧
      ∀ K : Matrix X X ℝ, IsFerromagnetic K → (∀ u v, u ≠ v → J u v ≤ K u v) →
        signedCumulant (ferroLaw ⊤ 1 J 0) x ≤ signedCumulant (ferroLaw ⊤ 1 K 0) x := by
  let n := Fintype.card ι
  let z (i : Fin n) := x ((Fintype.equivFin ι).symm i)
  let l := (List.ofFn fun i => basis (z i)).reverse
  have hl : l.length ≤ n := by simp [l]
  have hA (v : X → ℝ) (hv : v ∈ l) : v ∈ Set.range (basis : X → X → ℝ) := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hv)
    exact ⟨z i, hi⟩
  have hjet (K : Matrix X X ℝ) :
      jet l (psi K) 0 = (signedCumulant (ferroLaw ⊤ 1 K 0) x : ℂ) :=
    (psi_jet_signed K he hn z).trans (congrArg Complex.ofReal (signed_reindex _ x))
  have hs := isingPositiveJets (X := X) n
  have hp := hs.1 J hJ l hl hA
  rw [hjet J] at hp
  refine ⟨hp.1, fun K hK hJK => ?_⟩
  have hc := jet_mono_offDiagonal n hs.2 hJ hK hJK hl hA
  rw [hjet K, hjet J] at hc
  exact sub_nonneg.1 hc.1

omit [DecidableEq X] in
private theorem signed_rescale {b : ℝ} (hb : 0 < b) (J : Matrix X X ℝ) (x : ι → X) :
    signedCumulant (ferroLaw ⊤ b J 0) x =
      √b ^ Fintype.card ι * signedCumulant (ferroLaw ⊤ 1 (b • J) 0) x := by
  let μ := ferroLaw ⊤ 1 (b • J) 0
  have instRescaledProbability : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw_top 1 _ _
  have he := (isingNormalisation X b hb J 0).2
  rw [smul_zero] at he
  have hmap : jointCumulant (μ.map fun σ x => √b * σ x) (fun i φ => φ (x i)) =
      jointCumulant μ (fun i φ => √b * φ (x i)) := by
    rw [jointCumulant, jointCumulant]
    refine sum_congr rfl fun P _ => congrArg (_ * ·) (prod_congr rfl fun Q _ => ?_)
    have hT : Continuous (fun (σ : X → ℝ) x => √b * σ x) :=
      continuous_pi fun i => continuous_const.mul (continuous_apply i)
    have hF : Continuous (fun φ : X → ℝ => ∏ i ∈ Q, φ (x i)) :=
      continuous_finsetProd _ fun i _ => continuous_apply (x i)
    exact integral_map hT.aemeasurable hF.aestronglyMeasurable
  have hc := (jointCumulantMultilinear _ μ ι Unit (fun _ _ => √b) (fun i _ φ => φ (x i))
    (fun _ _ => integrable_ferroLaw_top 1 _ _ _)).2
  simp only [Fintype.sum_unique, prod_const, card_univ] at hc
  rw [signedCumulant, signedCumulant, he, hmap, hc]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem scale_ferro {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {b : ℝ} (hb : 0 ≤ b) :
    IsFerromagnetic (b • J) := ⟨hJ.1.smul _, fun x y h => mul_nonneg hb (hJ.2 x y h)⟩

private theorem ising {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x : ι → X)
    (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι) :
    0 ≤ signedCumulant (ferroLaw ⊤ b J 0) x ∧
      ∀ (b' : ℝ) (K : Matrix X X ℝ), IsFerromagnetic K → b ≤ b' → (∀ u v, J u v ≤ K u v) →
        signedCumulant (ferroLaw ⊤ b J 0) x ≤ signedCumulant (ferroLaw ⊤ b' K 0) x := by
  obtain ⟨hs, hm⟩ := ising_unit (scale_ferro hJ hb.le) x he hn
  refine ⟨by rw [signed_rescale hb]; exact mul_nonneg (by positivity) hs, fun b' K hK hbb hJK => ?_⟩
  have hb' := hb.trans_le hbb
  rw [signed_rescale hb, signed_rescale hb']
  have hh (u v : X) (huv : u ≠ v) : (b • J) u v ≤ (b' • K) u v :=
    mul_le_mul hbb (hJK u v) (hJ.2 u v huv) hb'.le
  exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg b) (Real.sqrt_le_sqrt hbb) _) (hm _ (scale_ferro hK hb'.le) hh) hs (by positivity)

private noncomputable def blocked (g : ℝ≥0∞) (J : Matrix X X ℝ) (x : ι → X) (N : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Fintype.card ι / 2 - 1) *
    jointCumulant (blockSignLaw g J 0 N) (fun i σ => signBlockSpin g N σ (x i))

private theorem blockSignLaw_zero (g : ℝ≥0∞) (J : Matrix X X ℝ) (N : ℕ) :
    blockSignLaw g J 0 N = ferroLaw ⊤ 1 (blockMatrix g J N) 0 := by
  unfold blockSignLaw
  congr 1
  funext p
  simp

private theorem blocked_eq (g : ℝ≥0∞) (J : Matrix X X ℝ) (x : ι → X) (N : ℕ) :
    blocked g J x N = blockScale g N ^ Fintype.card ι *
      ∑ d : ι → Fin N, signedCumulant (ferroLaw ⊤ 1 (blockMatrix g J N) 0) (fun i => (x i, d i)) := by
  let μ := ferroLaw ⊤ 1 (blockMatrix g J N) 0
  have instBlockProbability : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw_top 1 _ _
  have he := (jointCumulantMultilinear _ μ ι (Fin N) (fun _ _ => blockScale g N)
    (fun i a σ => σ (x i, a)) (fun _ _ => integrable_ferroLaw_top 1 _ _ _)).2
  have hv : (fun (i : ι) (σ : X × Fin N → ℝ) => ∑ a : Fin N, blockScale g N * σ (x i, a)) =
      fun i σ => signBlockSpin g N σ (x i) := by
    funext i σ
    rw [signBlockSpin, mul_sum]
  rw [hv] at he
  rw [blocked, blockSignLaw_zero]
  change _ * jointCumulant μ _ = _
  rw [he, mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [signedCumulant, prod_const, card_univ]
  ring

omit [Fintype X] in
private theorem blockMatrix_symm {J : Matrix X X ℝ} (hJ : J.IsSymm) (g : ℝ≥0∞) (N : ℕ) :
    (blockMatrix g J N).IsSymm := by
  refine Matrix.IsSymm.ext fun p q => ?_
  by_cases h : p.1 = q.1
  · simp [blockMatrix, h]
  · simp [blockMatrix, h, Ne.symm h, hJ.apply q.1 p.1]

omit [DecidableEq X] [Fintype ι] in
private theorem expBounded_prod (s : Finset ι) (x : ι → X) :
    ExpBounded (fun φ => ∏ i ∈ s, φ (x i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (expBounded_const (X := X) 1)
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact expBounded_mul (expBounded_apply _) ih

private theorem blocked_tendsto {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (x : ι → X) :
    Tendsto (blocked g J x) atTop (𝓝 (signedCumulant (ferroLaw g b J 0) x)) := by
  have ha := (signApproximation X g b hg ht J hJ).2
  have hm (Q : Finset ι) :
      Tendsto (fun N => ∫ σ, ∏ i ∈ Q, signBlockSpin g N σ (x i) ∂blockSignLaw g J 0 N) atTop
        (𝓝 (∫ φ, ∏ i ∈ Q, φ (x i) ∂ferroLaw g b J 0)) :=
    (ha 0 _ (by fun_prop) (expBounded_prod Q x)).2.2
  simp only [signedCumulant, jointCumulant]
  exact Tendsto.const_mul _ (tendsto_finsetSum _ fun P _ =>
    Tendsto.const_mul _ (tendsto_finsetProd P.parts fun Q _ => hm Q))

private theorem blockScale_nonnegative (g : ℝ≥0∞) (N : ℕ) : 0 ≤ blockScale g N := by
  unfold blockScale
  positivity

private theorem quartic {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J)
    (x : ι → X) (he : Even (Fintype.card ι)) (hn : 0 < Fintype.card ι) :
    0 ≤ signedCumulant (ferroLaw g b J 0) x ∧
      ∀ (b' : ℝ) (K : Matrix X X ℝ), IsFerromagnetic K → (∀ u v, J u v ≤ K u v) →
        signedCumulant (ferroLaw g b J 0) x ≤ signedCumulant (ferroLaw g b' K 0) x := by
  have hJ' (b : ℝ) {L : Matrix X X ℝ} (hL : IsFerromagnetic L) : ∀ᶠ N in atTop, IsFerromagnetic (blockMatrix g L N) := by
    filter_upwards [(signApproximation X g b hg ht L hL).1] with N hN
    exact ⟨blockMatrix_symm hL.1 g N, fun a b _ => hN a b⟩
  have hlim := blocked_tendsto hg ht b hJ x
  constructor
  · apply le_of_tendsto_of_tendsto (f := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds hlim
    filter_upwards [hJ' b hJ] with N hN
    rw [blocked_eq]
    exact mul_nonneg (pow_nonneg (blockScale_nonnegative g N) _) (sum_nonneg fun d _ => (ising_unit hN _ he hn).1)
  · intro b' K hK hJK
    apply le_of_tendsto_of_tendsto hlim (blocked_tendsto hg ht b' hK x)
    filter_upwards [hJ' b hJ, hJ' b' hK] with N hJN hKN
    rw [blocked_eq, blocked_eq]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => (ising_unit hJN _ he hn).2 _ hKN ?_) (pow_nonneg (blockScale_nonnegative g N) _)
    intro a b _
    simp only [blockMatrix]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJK a.1 b.1) (sq_nonneg _))

end CumulantSigns

open _root_.Phi44Eps.Proofs.CumulantSigns in
/-- **Theorem 5.4** (lines 851–906). -/
public theorem cumulantSigns : Phi44Eps.CumulantSigns.Stmt := by
  classical
  intro X _ g ι _ _ x he hn
  constructor
  · intro b J hgb hJ
    refine ⟨hasExpMoments_ferroLaw hgb.1 b J 0, ?_⟩
    rcases eq_or_lt_of_le (le_top : g ≤ ⊤) with rfl | ht
    · exact (ising (hgb.2 rfl) hJ x he hn).1
    · exact (quartic hgb.1 ht b hJ x he hn).1
  · intro b b' J K hgb hJ hK hbb hJK
    rcases eq_or_lt_of_le (le_top : g ≤ ⊤) with rfl | ht
    · exact (ising (hgb.2 rfl) hJ x he hn).2 b' K hK hbb hJK
    · exact (quartic hgb.1 ht b hJ x he hn).2 b' K hK hJK

end Phi44Eps.Proofs
