module

public import SigmaModel.Proofs.Stiff.RegularSize.TreeEnvelopes
public import SigmaModel.Proofs.Euclid.Trees.Assembly
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.Quartic.Geometry
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Statements.Stiff.Inverse

/-! # Euclidean response bounds in the grid metrics for RegularSizeEstimate
(P2:L2625–2652). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped NNReal

private theorem graph_range {g : Grid} {d : ℕ} {a B : ℝ}
    {W : EuclidCoords g.X d → ℝ} (ha : 0 < a) (hL : 0 < (g.L : ℝ)) (hB : 0 ≤ B)
    (hW : ConditionalRange a B W) :
    letI := CompactMinimumTools.siteMetric g.fine
    ∃ H, EuclidRange W H (a / g.L) B := by
  let _ := CompactMinimumTools.siteMetric g.fine
  obtain ⟨H, hH, hnorm, hsum⟩ := hW
  refine ⟨H, div_pos ha hL, hB, hH, fun z x y v w => ?_, fun x => ?_⟩
  · exact hnorm z x y (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  · apply le_trans _ (hsum x)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y _
    change (siteDist x y : ℝ)^2 * Real.exp (a / g.L * siteDist x y) * H x y =
      H x y * (siteDist x y : ℝ)^2 * Real.exp (a * siteDist x y / g.L)
    rw [div_mul_eq_mul_div]
    ac_rfl

private theorem block_graph_metric {g : Grid} (hg : g.Legal) (hL : 0 < (g.L : ℝ)) :
    letI := CompactMinimumTools.siteMetric g.fine
    letI := CompactMinimumTools.siteMetric g.coarse
    ∀ x y : g.X, dist (g.index x) (g.index y) ≤ 2 + (g.L : ℝ)⁻¹ * dist x y := by
  let _ := CompactMinimumTools.siteMetric g.fine
  let _ := CompactMinimumTools.siteMetric g.coarse
  intro x y
  change (siteDist (g.index x) (g.index y) : ℝ) ≤ 2 + (g.L : ℝ)⁻¹ * siteDist x y
  have h := Pred.Distance.finite_index_dist g hg x y
  have h' : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ (siteDist x y : ℝ) / g.L := by
    apply (le_div_iff₀ hL).mpr
    rwa [mul_comm]
  rw [div_eq_mul_inv, mul_comm (siteDist x y : ℝ)] at h'
  linarith

private theorem graph_label_diameter {R m : ℕ} (I : Fin m → Site R R) :
    letI := CompactMinimumTools.siteMetric R
    (diameter I : ℝ) ≤ euclidDiameter (List.ofFn I) := by
  let _ := CompactMinimumTools.siteMetric R
  let D := euclidDiameter (List.ofFn I)
  have hD : 0 ≤ D := EuclidTreeSums.diameter_nonneg _
  have h (i j : Fin m) : (siteDist (I i) (I j) : ℝ) ≤ D := by
    change dist (I i) (I j) ≤ euclidDiameter (List.ofFn I)
    exact EuclidTreeSums.dist_le_diameter
      (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hd : diameter I ≤ ⌊D⌋₊ := CompactQuartic.diameter_le I
    (fun i j => (Nat.le_floor_iff hD).mpr (h i j))
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hD)

private theorem graph_rate_eq {L γ a B : ℝ} (hL : 0 < L) :
    euclidRate (γ / L^2) (a/L) B / L⁻¹ =
      min a (Real.sqrt (γ / (2*(B+1)))) := by
  have hs : Real.sqrt (γ / L^2 / (2 * (B+1))) =
      Real.sqrt (γ / (2 * (B+1))) / L := by
    rw [div_right_comm, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le]
  rw [euclidRate, hs, div_inv_eq_mul, min_mul_of_nonneg _ _ hL.le]
  simp only [div_mul_cancel₀ _ hL.ne']

/-- Grid version of the response estimate with the product of the vertex envelopes
retained. The displayed admissible rate is uniform in L. -/
theorem graph_free_energy_response
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {d m L : ℕ} (hm : 2 ≤ m) (hm₈ : m ≤ 8)
    {γ a B η : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hB : 0 ≤ B) (hη : 0 < η) :
    let r := min η (min a (Real.sqrt (γ/(2*(B+1)))))
    let ρ₀ := r/32
    let Q := 1 + ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum ρ₀
    let P := (d : ℝ)^2 * (2/(γ/(L : ℝ)^2)) * Real.exp (2*r) * Q^2
    let count (n : ℕ) := (n : ℝ)^(n+m) * P^(n-1)
    ∀ (g : Grid), g.Legal → g.L = L → ∀ (site : κ → g.Y)
      {b : ℝ} (_hb : 0 < b) {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords g.X d → ℝ},
      EuclidFamily U W (γ/(L : ℝ)^2) →
      ∀ θ ∈ U, ConditionalRange a B (W θ) →
      letI := CompactMinimumTools.siteMetric g.coarse
      ∀ (label : Fin m → κ) (A : List κ → List g.X → ℝ) (sizes : ℕ → ℕ → ℝ) (R S ε : ℝ),
        EuclidJetBound b W θ m (2*(m : ℝ≥0)) A →
        (∀ j k, 0 ≤ sizes j k) →
        (∀ J C, 2 ≤ J.length+C.length → J.length+C.length ≤ m →
          A J C ≤ sizes J.length C.length *
            Real.exp (-η * euclidDiameter (J.map site ++ C.map g.index))) →
        (∀ j k, 2 ≤ j+k → j+k ≤ m → sizes j k ≤ R) →
        (∀ j k, 4 < m → 2 ≤ j+k → j+k < m → sizes j k ≤ S) →
        (∀ j, 1 ≤ j → j ≤ 2 → sizes j 1 ≤ ε) →
        0 ≤ R → 0 ≤ S → 0 ≤ ε →
        |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (List.ofFn label) θ -
          (∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ))| ≤
          ((∑ n ∈ Finset.Icc 2 (2*m), count n * S^n) +
            (∑ n ∈ Finset.Icc 2 (2*m), count n * R^(n-1)) * ε) *
            Real.exp (-ρ₀ * diameter (site ∘ label)) := by
  intro r ρ₀ Q P count g hg hL site b hb U W hfamily θ hθ hRange label A sizes R S ε hjet
    hs hbud hR hS hε hRn hSn hεn
  let _ := CompactMinimumTools.siteMetric g.fine
  let _ := CompactMinimumTools.siteMetric g.coarse
  have hLg : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hLr : 0 < (L : ℝ) := hL ▸ hLg
  have hr : 0 < r := by dsimp [r]; positivity
  have hρ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  obtain ⟨H, hH⟩ := graph_range ha hLg hB hRange
  have hH' : EuclidRange (W θ) H (a / L) B := by simpa only [hL] using hH
  have hr' : min η (euclidRate (γ/(L : ℝ)^2) (a/L) B / (g.L : ℝ)⁻¹) = r := by
    rw [hL, graph_rate_eq hLr]
  have hρ' : ρ₀ ≤ r / (4*(m : ℝ)) := by
    dsimp [ρ₀]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast (by omega : 4*m ≤ 32))
  have hmass (Y : g.Y) : ∑ x : g.X, Real.exp (-(r/(4*(m : ℝ))) * dist Y (g.index x)) ≤ Q := by
    have hs := CompactMinimumTools.fine_exp_mass g _
      (CompactMinimumComparison.block_card_bound g hg) hρ Y
    have h' (x : g.X) : Real.exp (-(r/(4*(m : ℝ))) * dist Y (g.index x)) ≤
        Real.exp (-ρ₀ * siteDist (g.index x) Y) := by
      change Real.exp (-(r/(4*(m : ℝ))) * siteDist Y (g.index x)) ≤ _
      rw [Bg.PathGeometry.dist_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ') (by positivity))
    refine (Finset.sum_le_sum (fun x _ => h' x)).trans (hs.trans ?_)
    dsimp only [Q]
    push_cast
    rw [hL]
    linarith
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (DriftHighPrediction.latticeExpSum_pos hρ).le)
  have hlog : |euclidParamPartial (fun u => euclidFreeEnergy b (W u)) (List.ofFn label) θ -
      (∫ z, euclidJet W (List.ofFn label) [] θ z ∂euclidLaw b (W θ))| ≤
      euclidTreeMajorant d label (euclidKernel (γ/(L : ℝ)^2) (a/L) B) A := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
    exact EuclidLogTree.proof d (γ/(L : ℝ)^2) (a/L) B b U W hb hfamily
      θ hθ H hH' k label A hjet
  have ht := edged_response_bound (d := d) (γ := γ/(L : ℝ)^2) (a := a/L) (M := B)
    (η := η) (offset := 2) (scale := (g.L : ℝ)⁻¹) (Q := Q)
    g.index site hm (by positivity) (by positivity) hB hη (by positivity) (by positivity)
    hQ (block_graph_metric hg hLg) label A sizes R S ε hjet.1 hs hbud hR hS hε hRn hSn hεn
  dsimp only at ht
  rw [hr'] at ht
  have ht' := ht hmass
  refine hlog.trans (ht'.trans ?_)
  have hdiam : (diameter (site ∘ label) : ℝ) ≤ euclidDiameter ((List.ofFn label).map site) := by
    rw [List.map_ofFn]
    exact graph_label_diameter (site ∘ label)
  have he := Real.exp_le_exp.mpr (show -(r/(4*(m : ℝ))) *
      euclidDiameter ((List.ofFn label).map site) ≤ -ρ₀*diameter (site ∘ label) from by
    have h₁ := mul_le_mul_of_nonneg_left hdiam hρ.le
    have h₂ := mul_le_mul_of_nonneg_right hρ'
      (EuclidTreeSums.diameter_nonneg ((List.ofFn label).map site))
    linarith)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcount (n : ℕ) : 0 ≤ count n := by dsimp [count]; positivity
  have hpos : 0 ≤ (∑ n ∈ Finset.Icc 2 (2*m), count n * S^n) +
      (∑ n ∈ Finset.Icc 2 (2*m), count n * R^(n-1)) * ε := by positivity
  have hf (n : ℕ) : (n : ℝ)^(n+m) *
      ((d : ℝ)^2 * (2/(γ/(L : ℝ)^2)) * Real.exp (r*2) * Q^2)^(n-1) = count n := by
    dsimp only [count, P]
    rw [mul_comm r 2]
  simpa only [hf] using mul_le_mul_of_nonneg_left he hpos


/-- A common bound on the response coefficients of every order through eight. -/
theorem response_coefficients_uniform {k : ℕ} (hk : k ≤ 8) {P S R ε : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    let w (n : ℕ) := (n : ℝ)^(n+k) * P^(n-1)
    let C := 17*(16 : ℝ)^24*(max 1 P)^15
    ((∑ n ∈ Finset.Icc 2 (2*k), w n*S^n) +
      (∑ n ∈ Finset.Icc 2 (2*k), w n*R^(n-1))*ε) ≤
      C*(max 1 S)^16 + C*(max 1 R)^15*ε := by
  intro w C
  let I := Finset.Icc 2 (2*k)
  let H := (16 : ℝ)^24*(max 1 P)^15
  have hcard : (I.card : ℝ) ≤ 17 := by
    have hi : I ⊆ Finset.range 17 := fun n hn =>
      Finset.mem_range.mpr (by dsimp [I] at hn; have := (Finset.mem_Icc.mp hn).2; omega)
    have h := Finset.card_le_card hi
    exact_mod_cast (by simpa using h : I.card ≤ 17)
  have hw (i) (hi : i ∈ I) : w i ≤ H := by
    have h := (Finset.mem_Icc.mp hi).2
    have hs : (i : ℝ) ≤ 16 := by exact_mod_cast (show i ≤ 16 by omega)
    have h₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hs (i+k)).trans
      (pow_le_pow_right₀ (by norm_num) (show i+k ≤ 24 by omega))
    have h₂ := (pow_le_pow_left₀ hP (le_max_right 1 P) (i-1)).trans
      (pow_le_pow_right₀ (le_max_left 1 P) (show i-1 ≤ 15 by omega))
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hsum (A : ℝ) (hA : 0 ≤ A) (p : ℕ → ℕ) (q : ℕ) (hp : ∀ i ∈ I, p i ≤ q) :
      ∑ i ∈ I, w i * A^(p i) ≤ C * (max 1 A)^q := by
    calc
      _ ≤ ∑ i ∈ I, H * (max 1 A)^q := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hpow := (pow_le_pow_left₀ hA (le_max_right 1 A) (p i)).trans
          (pow_le_pow_right₀ (le_max_left 1 A) (hp i hi))
        exact mul_le_mul (hw i hi) hpow (by positivity) (by dsimp [H]; positivity)
      _ = (I.card : ℝ) * (H * (max 1 A)^q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_right hcard (by dsimp [H]; positivity)).trans_eq (by
          dsimp [C,H]
          ring)
  have hs := hsum S hS (fun i => i) 16 (fun i hi => by have := (Finset.mem_Icc.mp hi).2; omega)
  have hR' := hsum R hR (fun i => i-1) 15
    (fun i hi => by have := (Finset.mem_Icc.mp hi).2; omega)
  exact add_le_add hs (mul_le_mul_of_nonneg_right hR' hε)

end SigmaModel.RegularSizeEstimate

