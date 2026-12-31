module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Lift.FlatCost.PolyBounds
import SigmaModel.Proofs.Lift.FlatCost.PolyFold
import SigmaModel.Proofs.Lift.FlatCost.JetSum
import SigmaModel.Proofs.Lift.FlatCost.MeanBranch

/-! LiftFlatPoly, the truncated relative-chord action in the flat expansion (L3892–L3900). -/

public section

open scoped Topology
open Filter Set MvPolynomial

namespace SigmaModel

open LiftFlat

noncomputable section

private def polyBoundMass {h : ℕ} (σ : ℝ) (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  displacementWeight σ r + compensationWeight σ r

private theorem coef_sum_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {σ : ℕ → ℕ → ℝ} {B : ℝ} (hc : CoefBound (D.rules.poly D.level) σ B)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    (∑ r ∈ polyDisplacements D p.2, |polyCoef D p r| * polyBoundMass (σ p.1 p.2) r) ≤ B :=
  (hc p hp).2 _

private theorem poly_approx_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {g : StepGrid} (hg : g.IsLawful) (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    {σ : ℕ → ℕ → ℝ} {B a N : ℝ} (ha : 0 < a) (hN : 0 ≤ N)
    (hσ : ∀ p ∈ polyOrders, p.1 = 1 → 4 * a ≤ σ p.1 p.2)
    (hc : CoefBound (D.rules.poly D.level) σ B)
    (hP : ∀ h ≤ 2, liftPolyNorm (fun _ => 1) (leadingPairPoly h n) ≤ N)
    (x : Fine D) :
    liftPolyNorm (D.polyWeight a (D.chart.parent x)) (leadingAt D x) ≤
      (polyOrders.card : ℝ) * (N * Real.exp (4 * a * (costRadius g + 1)) * B) := by
  classical
  let w := D.polyWeight a (D.chart.parent x)
  have hw (i : D.InputCoord ⊕ D.OutputCoord) : 0 ≤ w i := by
    cases i <;> exact (Real.exp_pos _).le
  let G := Real.exp (4 * a * (costRadius g + 1))
  have hG : 0 < G := Real.exp_pos _
  have hB : 0 ≤ B := by
    have h := (hc (1, 1) (by simp [polyOrders])).2 ∅
    simpa using h
  unfold leadingAt
  refine (polyNorm_sum w hw _ _).trans ((Finset.sum_le_sum
    (g := fun _ => N * G * B) fun p hp => ?_).trans_eq
      (by simp only [Finset.sum_const, nsmul_eq_mul, G]))
  by_cases hp₁ : p.1 = 1
  · have hp₂ : p.2 ≤ 2 := by
      rcases poly_order_mem hp with he | he
      · exact he.2
      · omega
    rw [ite_eq_left hp₁]
    refine (polyNorm_sum w hw _ _).trans ?_
    have hh (r : Fin p.2 → Site 0 0 × Site 0 0) :
        liftPolyNorm w (C (polyCoef D p r) * ∑ c, C (componentCoeff r c) * polyLeading D x r c) ≤
          (N * G) * (|polyCoef D p r| * polyBoundMass (σ p.1 p.2) r) := by
      have hm : 0 ≤ polyBoundMass (σ p.1 p.2) r := by
        unfold polyBoundMass displacementWeight compensationWeight
        split_ifs <;> exact add_nonneg
          (Finset.prod_nonneg fun _ _ => by unfold polyWeight; positivity) (by positivity)
      calc
        _ ≤ |polyCoef D p r| * (∑ c, liftPolyNorm w
              (C (componentCoeff r c) * polyLeading D x r c)) :=
            (polyNorm_C_mul_le w hw _ _).trans
              (mul_le_mul_of_nonneg_left (polyNorm_sum w hw _ _) (abs_nonneg _))
        _ ≤ |polyCoef D p r| * (N * G * polyBoundMass (σ p.1 p.2) r) :=
          mul_le_mul_of_nonneg_left
            ((polyLeading_norm D hg hgrid hT ha (hσ p hp hp₁) (by omega) x r).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP p.2 hp₂) hG.le) hm))
            (abs_nonneg _)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun r _ => hh r).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (coef_sum_bound D hc hp) (mul_nonneg hN hG.le)
  · rw [ite_eq_right hp₁]
    simp only [liftPolyNorm, support_zero, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hN hG.le) hB

private def SmoothBound {I : Type} [Fintype I] {n : ℕ} (F : Slice I n → ℝ) (J : ℝ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Slice I n), ‖L‖ ≤ 1 → ∀ (a : Slice I n) (p : E),
      a + L p ∈ sliceBox I n → ContDiffAt ℝ 5 (fun q => F (a + L q)) p ∧
        ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (fun q => F (a + L q)) p‖ ≤ J

private theorem SmoothBound.mono {I : Type} [Fintype I] {n : ℕ} {F : Slice I n → ℝ}
    {J K : ℝ} (h : SmoothBound F J) (hle : J ≤ K) : SmoothBound F K := by
  intro E _ _ L hL a p hp
  obtain ⟨hd, hb⟩ := h L hL a p hp
  exact ⟨hd, fun j hj => (hb j hj).trans hle⟩

private theorem poly_slice_bound (n : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ h ≤ 3,
      SmoothBound (scaledPairProduct (n := n) (h := h)) J ∧
      SmoothBound (correctedPairProduct (n := n) (h := h)) J := by
  classical
  have hx (h : Fin 4) : ∃ J : ℝ, 0 < J ∧
      SmoothBound (scaledPairProduct (n := n) (h := h.val)) J ∧
      SmoothBound (correctedPairProduct (n := n) (h := h.val)) J := by
    obtain ⟨A, hA, hS⟩ := slice_jet
      (fun _ hp => scaledPairProduct_smooth (h := h.val) (n := n) hp)
    obtain ⟨B, hB, hC⟩ := slice_jet
      (fun _ hp => correctedPairProduct_smooth (h := h.val) (n := n) hp)
    exact ⟨A + B, by positivity, SmoothBound.mono hS (by linarith),
      SmoothBound.mono hC (by linarith)⟩
  choose J hJ hB using hx
  let K := 1 + ∑ i, J i
  have hK : 0 ≤ ∑ i, J i := Finset.sum_nonneg fun i _ => (hJ i).le
  refine ⟨K, by dsimp only [K]; linarith, ?_⟩
  intro h hh
  let i : Fin 4 := ⟨h, by omega⟩
  have hle : J i ≤ K := (Finset.single_le_sum (fun i _ => (hJ i).le)
    (Finset.mem_univ i)).trans (by dsimp [K]; linarith)
  exact ⟨SmoothBound.mono (hB i).1 hle, SmoothBound.mono (hB i).2 hle⟩

private theorem poly_jet_at {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {σ : ℕ → ℕ → ℝ} {B J : ℝ} (_hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hc : CoefBound (D.rules.poly D.level) σ B)
    (hlocal : ∀ h ≤ 3,
      SmoothBound (scaledPairProduct (n := n) (h := h)) J ∧
      SmoothBound (correctedPairProduct (n := n) (h := h)) J)
    {R : ℝ} (hR : (n + 1 : ℝ) ≤ R)
    (hR₂ : (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58 ≤ R)
    (hg : |spinNoise D.strength| * R ≤ 1 / 64)
    (hs : 1 ≤ Real.log D.strength) (e : Sph n) (x : Fine D) :
    (∀ p ∈ D.commonBox 58, ContDiffAt ℝ 5 (polyErrorAt D R e x) p) ∧
      LiftJetLe 5 (D.commonBox 58) ((polyOrders.card : ℝ) *
        (D.strength⁻¹ ^ 2 * R ^ 6 * J * B)) (polyErrorAt D R e x) := by
  classical
  let S := D.commonBox 58
  have hR₁ : 1 ≤ R := (show (1 : ℝ) ≤ n + 1 by linarith [Nat.cast_nonneg (α := ℝ) n]).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  let M := D.strength⁻¹ ^ 2 * R ^ 6 * J
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let f (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) (c : PolyComponent) :=
    fun q => (D.strength⁻¹ ^ 2 * polyCoef D p r * componentCoeff r c) * polyPiece D p r R e x c q
  have hpiece (p : ℕ × ℕ) (hp : p ∈ polyOrders) (r : Fin p.2 → Site 0 0 × Site 0 0)
      (c : PolyComponent) (q : D.CommonCoords) (hq : q ∈ S) :
      ContDiffAt ℝ 5 (f p r c) q ∧ ∀ j ≤ 5,
        ‖iteratedFDeriv ℝ j (f p r c) q‖ ≤ M * (|polyCoef D p r| * |componentCoeff r c|) := by
    let X := polySites D x r c
    have hsc := commonOpen_scaled D (commonBox_subset_open D hs hq)
    have hw : (n + 1 : ℝ) * ‖q.1‖ ≤ R := hsc.1.trans hR₂
    have hz : (n + 1 : ℝ) * ‖q.2‖ ≤ R := hsc.2.trans hR₂
    have hmem := sliceAt_mem D R e X (D.chart.parent ∘ X) q hR₀ hg hw hz
    have hL := sliceMap_bound D R hR X (D.chart.parent ∘ X)
    have hle : p.2 ≤ 3 := by rcases poly_order_mem hp with he | he <;> omega
    let a : Slice (PairLabels p.2) n := ((spinNoise D.strength * R) ^ 2, (e : Amb n), 0, 0)
    let l := sliceMap D R X (D.chart.parent ∘ X)
    have hcoeff (k : ℕ) (hk : k ≤ 6) :
        |(D.strength⁻¹ ^ 2 * polyCoef D p r * componentCoeff r c) * R ^ k| * J ≤
          M * (|polyCoef D p r| * |componentCoeff r c|) := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg D.strength⁻¹),
        abs_of_nonneg (pow_nonneg hR₀.le k)]
      calc
        _ ≤ (D.strength⁻¹ ^ 2 * |polyCoef D p r| * |componentCoeff r c|) * R ^ 6 * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁ hk)
            (by positivity)) hJ
        _ = _ := by dsimp [M]; ring
    have transfer (F : Slice (PairLabels p.2) n → ℝ) (hF : SmoothBound F J)
        (k : ℕ) (hk : k ≤ 6) :
        let v := fun q : D.CommonCoords =>
          ((D.strength⁻¹ ^ 2 * polyCoef D p r * componentCoeff r c) * R ^ k) * F (a + l q)
        ContDiffAt ℝ 5 v q ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j v q‖ ≤
          M * (|polyCoef D p r| * |componentCoeff r c|) := by
      intro v
      obtain ⟨hf, hb⟩ := hF l hL a q hmem
      refine ⟨contDiffAt_const.mul hf, fun j hj => ?_⟩
      have hj' : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hj
      change ‖iteratedFDeriv ℝ j
        (((D.strength⁻¹ ^ 2 * polyCoef D p r * componentCoeff r c) * R ^ k) •
          (fun y => F (a + l y))) q‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hf.of_le hj'), norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb j hj) (abs_nonneg _)).trans (hcoeff k hk)
    have hslice (y : D.CommonCoords) : polySlice D R e x r c y = a + l y := rfl
    by_cases hp₁ : p.1 = 1
    · have hp₂ : p.2 ≤ 2 := by rcases poly_order_mem hp with he | he <;> omega
      simpa only [f, polyPiece, ite_eq_left hp₁, mul_assoc, hslice] using
        transfer correctedPairProduct (hlocal p.2 hle).2 (2 * p.2 + 2) (by omega)
    · simpa only [f, polyPiece, ite_eq_right hp₁, mul_assoc, hslice] using
        transfer scaledPairProduct (hlocal p.2 hle).1 (2 * p.2) (by omega)
  have hcomp (p : ℕ × ℕ) (hp : p ∈ polyOrders) (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    jet_sum S (Finset.univ : Finset PolyComponent) (f p r)
      (fun c => M * (|polyCoef D p r| * |componentCoeff r c|))
      (fun c _ q hq => (hpiece p hp r c q hq).1)
      (fun c _ j hj q hq => (hpiece p hp r c q hq).2 j hj)
  have hrow (p : ℕ × ℕ) (hp : p ∈ polyOrders) :=
    jet_sum S (polyDisplacements D p.2) (fun r q => ∑ c, f p r c q)
      (fun r => M * (|polyCoef D p r| * polyBoundMass (σ p.1 p.2) r))
      (fun r _ => (hcomp p hp r).1)
      (fun r _ j hj q hq => ((hcomp p hp r).2.2 j hj q hq).trans (by
        calc
          _ = (M * |polyCoef D p r|) * ∑ c, |componentCoeff r c| := by
            simp only [Finset.mul_sum, mul_assoc]
          _ ≤ _ := by
            dsimp only [polyBoundMass]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (component_abs_sum (hc p hp).1.le r)
              (mul_nonneg hM (abs_nonneg _))))
  have hsum := jet_sum S polyOrders (fun p q => ∑ r ∈ polyDisplacements D p.2, ∑ c, f p r c q)
    (fun _ => M * B) (fun p hp => (hrow p hp).1)
    (fun p hp j hj q hq => ((hrow p hp).2.2 j hj q hq).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (coef_sum_bound D hc hp) hM))
  unfold polyErrorAt
  simpa only [S, f, M, Finset.sum_const, nsmul_eq_mul] using hsum

theorem LiftFlatPoly.proof : LiftFlatPoly.Stmt := by
  classical
  change LiftFlatPart .poly
  intro n _ φ A F L _ _ σ B d hσ hB
  let g := ordinaryGrid φ L
  let a := min (σ 1 1) (σ 1 2) / 4
  have ha : 0 < a := div_pos (lt_min (hσ (1, 1) (by simp [polyOrders]))
    (hσ (1, 2) (by simp [polyOrders]))) (by norm_num)
  let N := 1 + ∑ h : Fin 3, liftPolyNorm (fun _ => 1) (leadingPairPoly h.val n)
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
      polyNorm_nonneg _ (fun _ => zero_le_one) _)
  let C := 1 + (polyOrders.card : ℝ) * (N * Real.exp (4 * a * (costRadius g + 1)) * B)
  refine ⟨a, C, ha, by dsimp only [C]; positivity, 428, ?_⟩
  have hP (h : ℕ) (hh : h ≤ 2) : liftPolyNorm (fun _ => 1) (leadingPairPoly h n) ≤ N := by
    let i : Fin 3 := ⟨h, by omega⟩
    refine (Finset.single_le_sum (f := fun j : Fin 3 =>
      liftPolyNorm (fun _ => 1) (leadingPairPoly j.val n))
      (fun _ _ => polyNorm_nonneg _ (fun _ => zero_le_one) _) (Finset.mem_univ i)).trans ?_
    dsimp only [N]
    linarith
  have haσ (p : ℕ × ℕ) (hp : p ∈ polyOrders) (hp₁ : p.1 = 1) : 4 * a ≤ σ p.1 p.2 := by
    have h : 4 * a = min (σ 1 1) (σ 1 2) := by dsimp [a]; ring
    rw [h]
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact min_le_right _ _
    · exact min_le_left _ _
    all_goals omega
  obtain ⟨b₀, hb₀, hscale⟩ := flat_threshold n
  obtain ⟨J, hJ, hj⟩ := poly_slice_bound n
  intro Cjet
  let M : ℝ := 2 * (n + 1)
  refine ⟨8 * (L : ℝ) ^ 2 * M ^ 6 * (polyOrders.card : ℝ) * J * B, b₀,
    by
      have hcard : 0 < (polyOrders.card : ℝ) := by norm_num [polyOrders]
      have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
      positivity, hb₀, ?_⟩
  intro D hbD hD E
  let b := D.strength
  let s := Real.log b
  let R := M * s ^ 58
  have hb : 0 < b := (Real.exp_pos 1).trans (hb₀.trans_le hbD)
  obtain ⟨hs, hR, hR', hgR⟩ := hscale b hbD
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hgrid : D.grid = g := hD.1
  have hg : g.IsLawful := by
    rw [← hgrid]
    exact hD.2.1.lawful
  have hT := auxiliary_compatible φ L b
  have hcoef := hD.2.2.2.2.1
  have hsym := hD.2.2.2.2.2.1
  refine ⟨leadingAt D, fun x => ⟨leadingAt_degree D x,
    (poly_approx_bound D hg hgrid hT ha hN haσ hcoef hP x).trans
      (by dsimp only [C]; linarith)⟩, ?_⟩
  let H := fun q : D.CommonCoords => ∑ x : Fine D, polyErrorAt D R E x q
  let Δ := fun q : D.CommonCoords =>
    let v := D.commonRead E q
    let ξ := D.chart.flatCoords E q.1 q.2
    LiftActionPart.value D .poly v.1 v.2 - LiftActionPart.quadratic D .poly q.1 ξ -
      b⁻¹ * ∑ x, D.evalCommon (leadingAt D x) (q.1, ξ)
  have hΔ (q : D.CommonCoords) (hq : q ∈ commonOpen D) : Δ q = H q := by
    have hscaled := commonOpen_scaled D hq
    have h := poly_fold_eq D hsym E q hR₀ hR' (zero_lt_one.trans_le hs) hb hgR
      hscaled.1 hscaled.2
    dsimp only [Δ, LiftActionPart.quadratic]
    rw [h]
    ring
  let K := (polyOrders.card : ℝ) * (b⁻¹ ^ 2 * R ^ 6 * J * B)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH := jet_sum (D.commonBox 58) (Finset.univ : Finset (Fine D)) (polyErrorAt D R E)
    (fun _ => K) (fun x _ => (poly_jet_at D hB.le hJ.le hcoef hj hR le_rfl hgR hs E x).1)
    (fun x _ => (poly_jet_at D hB.le hJ.le hcoef hj hR le_rfl hgR hs E x).2.2)
  have hnK : 0 ≤ ∑ _ : Fine D, K := by positivity
  have hH' := jet_anchored (D.commonBox 58) (anchor D) (anchor_le D) (anchor_maps D hs)
    H _ hnK hH.1 hH.2
  have he (q : D.CommonCoords) (hq : q ∈ D.commonBox 58) :
      (fun y => H y - H (anchor D y)) =ᶠ[𝓝 q] fun y => Δ y - Δ (y.1, 0) := by
    filter_upwards [(commonOpen_isOpen D).mem_nhds (commonBox_subset_open D hs hq)] with y hy
    have hy' : (y.1, (0 : D.InputCoord → ℝ)) ∈ commonOpen D := by
      refine ⟨hy.1, ?_⟩
      rw [norm_zero]
      positivity
    change H y - H (y.1, 0) = _
    rw [hΔ _ hy, hΔ _ hy']
  obtain ⟨hd, hJ⟩ := jet_of_eventuallyEq he hH'.1 hH'.2
  refine ⟨hd, hJ.1, fun j hj q hq => (hJ.2 j hj q hq).trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn := (auxiliary_card (L := L) hs).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hK)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  dsimp only [K, R]
  ring

end

end SigmaModel

