module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Proofs.S1011.Chains.Wick
public import Phi44.Proofs.S1011.Chains.Step
import Phi44.Proofs.S1011.Chains.Uniform
import Phi44.Proofs.S1011.Chains.Comparison
import Phi44.Proofs.S1011.Chains.WickCumulants
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S12.OneLink.Transport

/-! Lemma 11.1, two chains (paper lines 3455–3524). -/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

public theorem twoChains_of (h1 : Phi44.ConditionalLawBounds.Stmt) (h2 : Phi44.TransferBounds.Stmt)
    (h3 : Phi44.CumulantBounds.LargeBase.Stmt) (h4 : Phi44.MixtureCoercivity.Stmt)
    (h5 : Phi44.HelfferSjostrand.Covariance.Stmt) (h6 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h7 : Phi44.TransferMatrix.ExistsUnique.Stmt) (h8 : Phi44.ConditionalExpectation.Gradient.Stmt)
    (h9 : Phi44.JointCumulant.DerivCoarse.Stmt) (_h10 : Phi44.JointCumulant.DerivParameter.Stmt)
    (h11 : Phi44.JointCumulant.multilinear.Stmt) (h12 : Phi44.LeonovShiryaev.Stmt)
    (h13 : Phi44.ObservationPosterior.Stmt) : Phi44.TwoChains.Stmt := by
  classical
  have hCon := chains_contraction_of h1 h2 h4 h7 h8
  have hComp := chains_pair_comparison_of h1 h2 h4 h5 h6 h7 h8 h13
  obtain ⟨α, hα, h4⟩ := h4
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hnear (R : ℝ) (hR : 0 < R) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 R := Ioo_mem_nhdsGT hR
  filter_upwards [hnear 1 one_pos, h1, h3, h4, hCon, hComp] with c₀ hc₀ h1 h3 h4 hCon hComp
  filter_upwards [h1, h3, h4, hCon, hComp] with ϱ h1 h3 h4 hCon hComp
  filter_upwards [h1, h3, h4, hCon, hComp] with κ h1 h3 h4 hCon hComp
  filter_upwards [h1, h3, h4, hCon, hComp] with δ h1 h3 h4 hCon hComp
  filter_upwards [h1, h3, h4, hCon, hComp] with Λ h1 h3 h4 hCon hComp
  filter_upwards [hpos, h1, h4, hCon, hComp] with ζ hζ h1 h4 hCon hComp
  filter_upwards [hnear 4 (by norm_num), h1, h3, h4, hCon, hComp] with ϱ' hϱ' h1 h3 h4 hCon hComp
  obtain ⟨cut, hcut, hLarge⟩ := h3
  obtain ⟨_, _, h1⟩ := h1
  let r := ϱ' / 4
  have hr : r ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith only [hϱ'.1], by dsimp [r]; linarith only [hϱ'.2]⟩
  let Orders := Fin 6 × Fin 5
  have hOrders := Filter.eventually_all.mpr (fun j : Orders =>
    hLarge (j.1.val + 1) (j.2.val + 1) (by omega) (by omega) 1 le_rfl r hr)
  filter_upwards [eventually_ge_atTop 3, h1, h4, hCon, hComp, hOrders] with b hb h1 h4 hCon hComp hOrders
  choose D hD hOrders using hOrders
  let C := 1 + ∑ j : Orders, D j
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hD j).le)
  have hCD (j : Orders) : D j ≤ C :=
    (Finset.single_le_sum (f := D) (fun j _ => (hD j).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  filter_upwards [h1, h4, hCon, hComp, hnear (cut b) (hcut b)] with ε₀ h1 h4 hCon hComp hε₀
  intro θ hθ Λ' ς _ hOdd CH hCH
  obtain ⟨Cc, hCc, hComparison⟩ := hComp θ hθ Λ' ς hOdd CH hCH
  let Cw := chainsWickCumulantMass c₀ C CH
  let K := max Cc (max Cw (CH * Cw))
  have hK : 0 < K := hCc.trans_le (le_max_left _ _)
  have hCw : Cw ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCwCH : CH * Cw ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let α' := α * ((b : ℝ) ^ 2)⁻¹
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hα' : 0 < α' := by dsimp [α']; positivity
  have hWick (N : ℕ) [NeZero N] (hEven : Even N) (m : ℕ) (V : TorusField (b * N) → ℝ)
      (hV : IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N) ε₀ V)
      (he : ∀ φ, V (-φ) = V φ)
      (Cv : TorusSite (b * N) → TorusSite (b * N) → ℝ) (hCv : ∀ x y, |Cv x y| ≤ CH)
      (d : ℕ) (hd : d ≤ 4) (xs : Fin d → TorusSite (b * N))
      (H₁ : TorusField (b * N) → ℝ) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
      (hH₁ : Differentiable ℝ H₁) (hH₁' : Differentiable ℝ (fderiv ℝ H₁))
      (hD₁ : DerivBound r 1 H₁ a₁) (hD₁' : DerivBound r 2 H₁ a₁) := by
    obtain ⟨hs, hc⟩ := h4 θ hθ Λ' ς hOdd N hEven m V hV
    have hh := h1 θ hθ Λ' ς hOdd N hEven m V hV
    have hV₀ := oneLink_fderiv_even (hs.contDiff.differentiable (by simp)) he
    refine chains_wick_conditional_bounds h9 h11 h12 hOdd hb hc₀.1 hc₀.2.le hC hCH.le hα'
      hs (shift_mixture_hessianGE hα hc₀.1.le hζ.le hs hc)
      (fun p => (hh p).1) (fun p => (hh p).2.1) (fun p => (hh p).2.2.1) ?_
      Cv hCv hd xs H₁ ha₁ hH₁ hH₁' hD₁ hD₁'
    intro l k hl hl' hk hk' n' e s F A hF hA p y
    let j : Orders := (⟨l - 1, by omega⟩, ⟨k - 1, by omega⟩)
    have hlj : j.1.val + 1 = l := by dsimp [j]; omega
    have hkj : j.2.val + 1 = k := by dsimp [j]; omega
    have hLoc := hOrders j
    rw [hlj, hkj] at hLoc
    have hbnd := (hLoc ε₀ ⟨hε₀.1, hε₀.2.le⟩ θ hθ Λ' ς hOdd N hEven m V hV hV₀
      n' e s F A hF hA p y).2.2
    have henv : 0 ≤ envGrowth (cumulantRate c₀ l k) 1 y p := by
      unfold envGrowth
      simp only [Pi.one_apply, one_mul]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
    exact hbnd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCD j) (Finset.prod_nonneg fun j _ => (hF j).nonneg)) henv)
  refine ⟨K, hK, ?_, ?_⟩
  · intro N _ hEven m V hV he
    obtain ⟨hDom, hstep⟩ := hCon θ hθ Λ' ς hOdd N hEven m V hV he
    refine ⟨hDom, hstep, ?_⟩
    intro Cv hCv d hd xs H₁ a₁ ha₁ hH₁ hH₁' hD₁ hD₁'
    obtain ⟨hMom, ⟨f, hf, hfs⟩, _⟩ :=
      hWick N hEven m V hV he Cv hCv d hd xs H₁ a₁ ha₁ hH₁ hH₁' hD₁ hD₁'
    exact ⟨hMom, f, hf, hfs.trans (mul_le_mul_of_nonneg_right hCw ha₁)⟩
  · intro Q _ hQ M k n hnM HA HB a hA hB hEnergy hMom hDiff
    obtain ⟨hComp, hErr⟩ := hComparison Q hQ M k n hnM HA HB a hA hB hEnergy hMom hDiff
    refine ⟨?_, ?_, ?_⟩
    · intro i hki hin F f hf
      obtain ⟨hIA, hIB, hh⟩ := hComp i hki hin F f hf
      have hnon : 0 ≤ ∑ j ∈ Finset.Ico i n, (1 / 2 : ℝ) ^ (j - i) * a j :=
        Finset.sum_nonneg fun j hj => mul_nonneg (pow_nonneg (by norm_num) _)
          (hDiff j (hki.trans (Finset.mem_Ico.mp hj).1) (Finset.mem_Ico.mp hj).2).1
      exact ⟨hIA, hIB, hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hnon (by positivity)))
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hf.2.1 x z))⟩
    · intro i hki hi F f hf
      obtain ⟨hI, hIP, hh⟩ := hErr i hki hi F f hf
      exact ⟨hI, hIP, hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hDiff i hki hi).1)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hf.2.1 x z))⟩
    · intro i hki hi V hV he Cv hCv d hd xs H₁ H₂ a₁ a₂ ha₁ ha₂ hH₁ hH₁' hD₁ hD₁' hH₂ hH₂' hD₂ hD₂'
      have hEven : Even (levelSide Q b M (i + 1)) := hQ.mul_right _
      obtain ⟨hMom', hBound⟩ := (hWick _ hEven i V hV he Cv hCv d hd xs H₁ a₁ ha₁ hH₁ hH₁' hD₁ hD₁').2.2
        H₂ a₂ ha₂ hH₂ hH₂' hD₂ hD₂'
      have hco x := le_self_add.trans (hMom (i + 1) (hki.trans (Nat.le_succ _)) hi x)
      exact ⟨hMom', (hBound (gibbsLaw (HA (i + 1))) CH hCH.le hco).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCwCH ha₁) ha₂))⟩

end Phi44.Proofs
