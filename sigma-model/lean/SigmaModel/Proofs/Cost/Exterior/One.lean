module

public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.Cost.Exterior.Fibre
public import SigmaModel.Proofs.Cost.Exterior.Dual
public import SigmaModel.Proofs.Cost.Exterior.Rotation
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSubWeighted
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! CostOneExterior, L4814–L4819: conditional subdivision with exterior coefficients. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostExterior

open FormCalc FormCalc.Subdivision

private structure Source (n R N : ℕ) [NeZero R] (β : ℝ) (Q : Finset (Site R R)) where
  E : Fin N → Finset (Site R R)
  cells : ∀ i, (E i).Nonempty ∧ E i ⊆ Q
  disjoint : ∀ i j, i ≠ j → Disjoint (E i) (E j)
  A : Fin N → Matrix (Fin n) (Fin n) ℝ
  skew : ∀ i, (A i).transpose = -A i
  a : Fin N → Config (Site R R) n → ℝ
  coefficients : ∀ i, Measurable (a i) ∧ MemLp (a i) 2 (torusLaw β R R n) ∧
    DependsOn (a i) ((E i : Set (Site R R))ᶜ)

variable {n R N : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)}

private noncomputable def Source.U (S : Source n R N β Q) :
    Config (Site R R) n → Idx (Site R R) n 1 → ℝ :=
  fun η I => ∑ i, rotArr (𝕜 := ℝ)
    (fun x => if x ∈ S.E i then S.a i η else 0) (fun _ => S.A i) η I

private theorem Source.U_apply (S : Source n R N β Q)
    (η : Config (Site R R) n) (I : Idx (Site R R) n 1) :
    S.U η I = ∑ i, (if (I 0).1 ∈ S.E i then S.a i η else 0) *
      rotField (S.A i) η (I 0).1 (I 0).2 := by
  simp [Source.U, rotArr, rotField, oneArr]

omit [NeZero R] in
private theorem continuous_rotation_coord (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Site R R) (j : Fin n) :
    Continuous (fun η : Config (Site R R) n => rotField A η x j) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    (L.continuous.comp (continuous_subtype_val.comp (continuous_apply x)))

private theorem Source.measurable (S : Source n R N β Q) : Measurable S.U := by
  apply Measurable.of_eval
  intro I
  simp_rw [S.U_apply]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul _ (continuous_rotation_coord (S.A i) (I 0).1 (I 0).2).measurable
  split_ifs
  · exact (S.coefficients i).1
  · exact measurable_const

private theorem Source.support (S : Source n R N β Q) (η : Config (Site R R) n)
    (I : Idx (Site R R) n 1) (hI : ∀ i, (I 0).1 ∉ S.E i) : S.U η I = 0 := by
  simp [S.U_apply, hI]

private theorem Source.coord_memLp (S : Source n R N β Q)
    (I : Idx (Site R R) n 1) :
    MemLp (fun η => S.U η I) 2 (torusLaw β R R n) := by
  simp_rw [S.U_apply]
  apply memLp_finsetSum
  intro i _
  by_cases hi : (I 0).1 ∈ S.E i
  · simp only [ite_eq_left hi]
    let f : Config (Site R R) n → ℝ :=
      fun η => rotField (S.A i) η (I 0).1 (I 0).2
    have hc : Continuous f := continuous_rotation_coord _ _ _
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ((S.coefficients i).2.1.mul_const M).of_le
      ((S.coefficients i).1.mul hc.measurable).aestronglyMeasurable
      (.of_forall fun η => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM η (Set.mem_univ η)).trans (le_abs_self M))
      (norm_nonneg _)
  · simp [hi]

private theorem Source.local_memLp (S : Source n R N β Q) (Y : Finset (Site R R)) :
    MemLp (fun η => arr (fun I : Idx Y n 1 => S.U η fun k => ((I k).1, (I k).2)))
      2 (torusLaw β R R n) := by
  apply MemLp.of_eval_piLp
  intro I
  simpa [arr] using S.coord_memLp (fun k => ((I k).1, (I k).2))

private theorem Source.cell_restriction (S : Source n R N β Q) (i : Fin N)
    (η : Config (Site R R) n) :
    boxArr (S.E i) S.U η =
      S.a i η • boxArr (S.E i) (rotArr (fun _ => 1) fun _ => S.A i) η := by
  funext q I
  have ha : S.a i (glue (S.E i) q η) = S.a i η :=
    (S.coefficients i).2.2 (fun x hx => glue_of_notMem q η hx)
  simp only [boxArr, S.U_apply, Pi.smul_apply, smul_eq_mul, rotArr, oneArr, one_mul]
  rw [Finset.sum_eq_single i]
  · simp [ha, (I 0).1.property, rotField]
  · intro j _ hj
    have hnot : (↑(I 0).1 : Site R R) ∉ S.E j := fun hx =>
      Finset.disjoint_left.mp (S.disjoint j i hj) hx (I 0).1.property
    simp [hnot]
  · simp

private noncomputable def Source.cellCost (S : Source n R N β Q) (h : Fin N → ℝ)
    (i : Fin N) (η : Config (Site R R) n) : ℝ :=
  minCost (fun _ : S.E i => h i / Real.sqrt β) (boxCls β (S.E i) S.U η)

private theorem Source.cellCost_eq (S : Source n R N β Q) (hn : 0 < n)
    (hβ : 0 < β) (h : Fin N → ℝ) (hh : ∀ i, 0 < h i)
    (i : Fin N) (η : Config (Site R R) n) :
    S.cellCost h i η = (S.a i η) ^ 2 * ((S.E i).card *
      rotCost (condLaw β (S.E i) η) (β / (h i) ^ 2) (S.A i)) :=
  rotation_cost_of_restriction hn β (h i) hβ (hh i) (S.E i) (S.cells i).1
    η (S.A i) (S.skew i) S.U (S.a i η) (S.cell_restriction i η)

private theorem Source.cellCost_nonneg (S : Source n R N β Q) (h : Fin N → ℝ)
    (i : Fin N) (η : Config (Site R R) n) : 0 ≤ S.cellCost h i η :=
  sq_nonneg _

private theorem Source.subdivision (S : Source n R N β Q) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) (h : Fin N → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ r)
    (η : Config (Site R R) n)
    (hLp : MemLp (fun q => arr (boxArr Q S.U η q)) 2 (condLaw β Q η)) :
    (∀ i, Integrable (fun q => S.cellCost h i (glue Q q η)) (condLaw β Q η)) ∧
      minCost (fun _ : Q => r / Real.sqrt β) (boxCls β Q S.U η) ≤
        ∑ i, ∫ q, S.cellCost h i (glue Q q η) ∂condLaw β Q η := by
  have hsub := CostSubWeighted.proof ℝ n R R hn β Q η ∅ (fun _ => 0)
    contDiff_const (fun _ _ _ => rfl) (Fin N) S.E S.disjoint
    (fun i => ⟨(S.cells i).2, Finset.disjoint_empty_right _⟩)
    (fun _ => r / Real.sqrt β) (fun i => h i / r)
    (fun i => ⟨div_nonneg (hh i).1.le hr.le, (div_le_one hr).2 (hh i).2⟩)
    S.U S.measurable S.support
  have hdensity : (condLaw β Q η).withDensity
      (fun _ => ENNReal.ofReal (Real.exp (-(0 : ℝ)))) = condLaw β Q η := by simp
  simp only [hdensity] at hsub
  obtain ⟨hi, hb⟩ := hsub hLp
  have hs (i : Fin N) : h i / r * (r / Real.sqrt β) = h i / Real.sqrt β := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hr.ne']
  rw [hdensity] at hb
  simpa only [hs, Source.cellCost, boxCls] using And.intro hi hb

private noncomputable def Source.weightedCost (S : Source n R N β Q)
    (h : Fin N → ℝ) (v : Config (Site R R) n → ℝ) (η : Config (Site R R) n) : ℝ :=
  v η * ∑ i, S.cellCost h i η

private theorem Source.weightedCost_nonneg (S : Source n R N β Q) (h : Fin N → ℝ)
    {m : ℝ} {v : Config (Site R R) n → ℝ}
    (hv : IsExteriorWeight (torusLaw β R R n) Q m v) (η : Config (Site R R) n) :
    0 ≤ S.weightedCost h v η :=
  mul_nonneg (hv.nonneg _) (Finset.sum_nonneg fun i _ => S.cellCost_nonneg h i η)

private theorem Source.weightedCell_integrable (S : Source n R N β Q) (hn : 0 < n)
    (hG : Bg.IsGibbsLaw β (torusLaw β R R n)) (h : Fin N → ℝ)
    {m : ℝ} {v : Config (Site R R) n → ℝ}
    (hv : IsExteriorWeight (torusLaw β R R n) Q m v) (i : Fin N) :
    Integrable (fun η => v η * S.cellCost h i η) (torusLaw β R R n) := by
  let := hG.1
  have hi : Integrable (S.cellCost h i) (torusLaw β R R n) :=
    (box_fibre_integrable hn β (S.E i) _ (hG.2 (S.E i)) S.U S.measurable
      (S.local_memLp (S.E i)) (fun _ => h i / Real.sqrt β)).2
  obtain ⟨M, hM⟩ := hv.bounded
  exact hi.bdd_mul hv.measurable.aestronglyMeasurable (.of_forall fun η => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.nonneg η)]
    exact hM η)

private theorem Source.conditionalCost_ge (S : Source n R N β Q) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) (h : Fin N → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ r)
    {m : ℝ} {v : Config (Site R R) n → ℝ}
    (hv : IsExteriorWeight (torusLaw β R R n) Q m v)
    (η : Config (Site R R) n)
    (hLp : MemLp (fun q => arr (boxArr Q S.U η q)) 2 (condLaw β Q η)) :
    v η * minCost (fun _ : Q => r / Real.sqrt β) (boxCls β Q S.U η) ≤
      ∫ q, S.weightedCost h v (glue Q q η) ∂condLaw β Q η := by
  obtain ⟨hi, hb⟩ := S.subdivision hn r hr h hh η hLp
  have hvfix (q : Config Q n) : v (glue Q q η) = v η :=
    hv.exterior _ _ (fun x hx => glue_of_notMem q η hx)
  simp only [Source.weightedCost]
  simp_rw [hvfix]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  exact mul_le_mul_of_nonneg_left hb (hv.nonneg η)

private theorem test_energy (hn : 0 < n)
    (V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (D : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (hV : Measurable V) (hD : Measurable D)
    (hclass : ∀ᵐ η ∂torusLaw β R R n, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
      IsClass (boxCls β Q D η) (boxArr Q D η))
    (hNorm : costOneTestNorm β Q V D ≤ 1) :
    let g := fun η => ‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2
    Integrable g (torusLaw β R R n) ∧ (∫ η, g η ∂torusLaw β R R n) ≤ 1 := by
  intro g
  have hmV := aemeasurable_box_norm hn β Q _ V hV (hclass.mono fun _ h => h.1)
  have hmD := aemeasurable_box_norm hn β Q _ D hD (hclass.mono fun _ h => h.2)
  apply integrable_energy_le_one ((hmV.pow_const 2).add (hmD.pow_const 2))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  change (∫⁻ η, ENNReal.ofReal (g η) ∂torusLaw β R R n) ^ (1 / 2 : ℝ) ≤ 1 at hNorm
  have hb := ENNReal.rpow_le_rpow hNorm (show 0 ≤ (2 : ℝ) by norm_num)
  rw [← ENNReal.rpow_mul] at hb
  norm_num at hb
  exact hb

private theorem Source.pairing_le (S : Source n R N β Q) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) (h : Fin N → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ r)
    {m : ℝ} {v : Config (Site R R) n → ℝ}
    (hv : IsExteriorWeight (torusLaw β R R n) Q m v)
    (V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (D : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (η : Config (Site R R) n)
    (hLp : MemLp (fun q => arr (boxArr Q S.U η q)) 2 (condLaw β Q η))
    (hGraph : WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
      extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1) :
    |Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q S.U η⟫_ℝ| ≤
      Real.sqrt (∫ q, S.weightedCost h v (glue Q q η) ∂condLaw β Q η) *
        Real.sqrt (‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2) := by
  let G := extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1
  let M := minPair G (boxCls β Q S.U η)
  let g := ‖boxCls β Q V η‖ ^ 2 + ‖boxCls β Q D η‖ ^ 2
  have hp : |⟪boxCls β Q V η, boxCls β Q S.U η⟫_ℝ| ≤ ‖M‖ * Real.sqrt g :=
    graph_pairing_le G _ _ _ hGraph
  have hm := S.conditionalCost_ge hn r hr h hh hv η hLp
  have he : Real.sqrt (v η * minCost (fun _ : Q => r / Real.sqrt β)
      (boxCls β Q S.U η)) = Real.sqrt (v η) * ‖M‖ := by
    rw [Real.sqrt_mul (hv.nonneg η), minCost, Real.sqrt_sq (norm_nonneg _)]
  calc
    |Real.sqrt (v η) * ⟪boxCls β Q V η, boxCls β Q S.U η⟫_ℝ| =
        Real.sqrt (v η) * |⟪boxCls β Q V η, boxCls β Q S.U η⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt (v η) * (‖M‖ * Real.sqrt g) :=
      mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ = Real.sqrt (v η * minCost (fun _ : Q => r / Real.sqrt β)
        (boxCls β Q S.U η)) * Real.sqrt g := by rw [he, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _)

end SigmaModel.CostExterior


namespace SigmaModel

open FormCalc CostExterior

theorem CostOneExterior.proof : CostOneExterior.Stmt := by
  classical
  intro n R N _ hn _ β r hβ hr Q E hE hdis h hh A hA ν a ha m _ v hv V D hV hD hgraph hNorm U
  let S : Source n R N β Q := ⟨E, hE, hdis, A, hA, a, ha⟩
  have hn' : 0 < n := by omega
  have hG := Bg.TorusDisintegration.proof n hn' β R R
  let := hG.1
  have hF : Integrable (S.weightedCost h v) ν := by
    change Integrable (fun η => v η * ∑ i, S.cellCost h i η) ν
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => S.weightedCell_integrable hn' hG h hv i
  obtain ⟨_, hcond, hEq⟩ := Bg.CondLawFubini.proof n R R hn' β ν Q (hG.2 Q) ℝ _ hF
  have hLp := (box_fibre_integrable hn' β Q ν (hG.2 Q) S.U S.measurable
    (S.local_memLp Q) (fun _ => r / Real.sqrt β)).1
  obtain ⟨hTest, hTest_le⟩ := test_energy hn' V D hV hD
    (hgraph.mono fun _ h => ⟨h.1, h.2.1⟩) hNorm
  have hb : |costBoxPairing β Q v S.U V| ^ 2 ≤
      ∫ η, S.weightedCost h v η ∂ν := by
    rw [← hEq, costBoxPairing]
    apply integral_pairing_sq_le hcond hTest
      (fun η => integral_nonneg fun q => S.weightedCost_nonneg h hv (glue Q q η))
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) _ hTest_le
    filter_upwards [hLp, hgraph] with η hl hg
    exact S.pairing_le hn' r hr h hh hv V D η hl hg.2.2
  change |costBoxPairing β Q v S.U V| ^ 2 ≤ _
  apply hb.trans
  apply le_of_eq
  simp only [Source.weightedCost, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => S.weightedCell_integrable hn' hG h hv i)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [S.cellCost_eq hn' hβ h (fun i => (hh i).1)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with η
  change v η * ((a i η) ^ 2 * ((E i).card *
    rotCost (condLaw β (E i) η) (β / h i ^ 2) (A i))) =
    (E i).card * (v η * (a i η) ^ 2 *
      rotCost (condLaw β (E i) η) (β / h i ^ 2) (A i))
  ring

end SigmaModel
