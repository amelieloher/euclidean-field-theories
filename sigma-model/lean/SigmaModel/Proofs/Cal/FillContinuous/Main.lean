module

public import SigmaModel.Proofs.Cal.FillContinuous.Avoidance
public import SigmaModel.Proofs.Cal.FillContinuous.Box
public import SigmaModel.Proofs.Cal.FillContinuous.Dimensions
public import SigmaModel.Proofs.Cal.FillContinuous.FiniteExtension
public import SigmaModel.Proofs.Cal.FillContinuous.Radial

/-! # CalFillContinuous
A jointly Borel filling of the boundary grid, uniformly Lipschitz on the unit box.
P2:L4596–4602 and P2:L6209–6211. -/

public section

namespace SigmaModel.CalFillContinuous

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

private def extensionBound (n m : ℕ) (D : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * (36 * m * D)

private theorem extensionBound_nonneg (n m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ extensionBound n m D := by
  unfold extensionBound
  positivity

private theorem boundary_interpolant {n m K : ℕ} {D : ℝ} {a : Fin m → ℕ}
    (hm : 2 ≤ m) (hK : 0 < K) (ha : ∀ i, K ≤ a i ∧ a i ≤ 12 * K)
    (hD : 0 ≤ D) (hmesh : 2 * extensionBound n m D ≤ K) (p₀ : Sph n) :
    ∃ b : Config (Cal.rectBoundary a) n × (Fin m → ℝ) → Sph n, Measurable b ∧
      ∀ v : Config (Cal.rectBoundary a) n,
        (∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
          dist (v x) (v y) ≤ D / K) →
        (∀ x : Cal.rectBoundary a, b (v, gridPoint x.val) = v x) ∧
        ∀ x y, x ∈ boxBoundary m → y ∈ boxBoundary m →
          dist (b (v, x)) (b (v, y)) ≤ (4 * extensionBound n m D) * dist x y := by
  classical
  have hpos (i : Fin m) : 0 < a i := hK.trans_le (ha i).1
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have : Nonempty (Cal.rectBoundary a) := by
    let z : Cal.Rect m a := fun _ => 0
    refine ⟨⟨z, ?_⟩⟩
    simp only [Cal.rectBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨G, hG, hGgrid, hGlip⟩ :=
    exists_finset_euclidean_extension (J := Fin n) (fun z : Cal.rectBoundary a => gridPoint z.val)
      (show 0 ≤ 36 * (m : ℝ) * D by positivity)
  let A (vx : Config (Cal.rectBoundary a) n × (Fin m → ℝ)) : Amb n :=
    G (fun z => (vx.1 z).val, vx.2)
  have hA : Measurable A := by
    apply hG.measurable.comp
    exact (measurable_pi_iff.mpr fun z =>
      measurable_subtype_coe.comp ((measurable_pi_apply z).comp measurable_fst)).prodMk
        measurable_snd
  let b : Config (Cal.rectBoundary a) n × (Fin m → ℝ) → Sph n := sphereRead p₀ ∘ A
  refine ⟨b, (measurable_sphereRead p₀).comp hA, fun v hv => ?_⟩
  have hAg (i : Cal.rectBoundary a) : A (v, gridPoint i.val) = (v i).val := by
    apply hGgrid
    intro z w
    exact grid_lipschitz hm hK ha hD v hv z w
  have hAl (x y : Fin m → ℝ) :
      dist (A (v, x)) (A (v, y)) ≤ extensionBound n m D * dist x y := by
    simpa [A, extensionBound] using hGlip (fun z => (v z).val) x y
  have hnorm (x : Fin m → ℝ) (hx : x ∈ boxBoundary m) : 1 / 2 ≤ ‖A (v, x)‖ := by
    obtain ⟨z, hz⟩ := grid_near hK (fun i => (ha i).1) hx
    have hd := hAl x (gridPoint z.val)
    rw [hAg z, dist_eq_norm, dist_eq_norm] at hd
    have hu := mem_sphere_zero_iff_norm.mp (v z).property
    have hdiff : ‖A (v, x) - (v z).val‖ ≤ 1 / 2 :=
      hd.trans ((mul_le_mul_of_nonneg_left hz (extensionBound_nonneg n m hD)).trans
        (by rw [mul_one_div]; exact (div_le_iff₀ hk).mpr (by linarith)))
    have hrev := norm_sub_norm_le (v z).val (A (v, x))
    rw [hu, norm_sub_rev] at hrev
    linarith
  refine ⟨fun z => ?_, fun x y hx hy => ?_⟩
  · change sphereRead p₀ (A (v, gridPoint z.val)) = v z
    rw [hAg, sphereRead_of_mem]
  · have h := sphereRead_dist p₀ (by norm_num) (hnorm x hx) (hnorm y hy)
    change dist (b (v, x)) (b (v, y)) ≤ _
    refine h.trans ?_
    calc
      _ ≤ (2 / (1 / 2)) * (extensionBound n m D * dist x y) :=
        mul_le_mul_of_nonneg_left (hAl x y) (by norm_num)
      _ = _ := by ring

private theorem proof_impl : CalFillContinuous.Stmt := by
  intro n m hn hm hmn D hD
  have hm₂ : 2 ≤ m := by rcases hm with rfl | rfl <;> decide
  have hm₀ : 0 < m := by omega
  have hn₀ : 0 < n := by omega
  let p₀ : Sph n := ⟨EuclideanSpace.single (⟨0, hn₀⟩ : Fin n) (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let : Nonempty (Sph n) := ⟨p₀⟩
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : Nonempty (boxBoundary m) := nonempty_boxBoundary hm₀
  let : CompactSpace (boxBoundary m) := isCompact_iff_compactSpace.mp (isCompact_boxBoundary m)
  have hdim : dimH (univ : Set (boxBoundary m)) < dimH (univ : Set (Sph n)) := by
    have hlt : m - 1 < n - 1 := by omega
    exact (dimH_boxBoundary hm₀).trans_lt
      ((show (((m - 1 : ℕ) : ℝ≥0∞)) < ((n - 1 : ℕ) : ℝ≥0∞) by exact_mod_cast hlt).trans_le
        (dimH_sphere_lower hn₀))
  let L : ℝ≥0 := ⟨4 * extensionBound n m D,
    mul_nonneg (by norm_num) (extensionBound_nonneg n m hD.le)⟩
  obtain ⟨δ, hδ, hchoose⟩ := exists_measurable_avoiding hdim L
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ (by norm_num)
  let C := (2 / (ε / 2)) * (2 / (1 / 2) + 2 * (L : ℝ))
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * extensionBound n m D)
  let K₀ := max 2 k
  refine ⟨C, by dsimp [C]; positivity, K₀, le_max_left _ _, fun K hK a ha => ?_⟩
  have hKpos : 0 < K := by omega
  have hkK : k ≤ K := (le_max_right _ _).trans hK
  have hmesh := hk.le.trans (show (k : ℝ) ≤ K by exact_mod_cast hkK)
  obtain ⟨b, hb, hbprops⟩ := boundary_interpolant hm₂ hKpos ha hD.le hmesh p₀
  let f (p : Config (Cal.rectBoundary a) n × boxBoundary m) : Sph n := b (p.1, p.2.val)
  have hf : Measurable f := hb.comp (measurable_fst.prodMk
    (measurable_subtype_coe.comp measurable_snd))
  obtain ⟨pole, hpole, hsep⟩ := hchoose _ f hf
  refine ⟨fun vx => radialFill (boxCenter m) (1 / 2) (pole vx.1)
    (fun x => b (vx.1, x)) vx.2, measurable_radialFill _ _ pole hpole b hb, fun v hv => ?_⟩
  have hv' (x y : Cal.rectBoundary a) (h : Cal.rectDist x.val y.val = 1) :
      dist (v x) (v y) ≤ D / K := hv x y h
  obtain ⟨hbgrid, hblip⟩ := hbprops v hv'
  have hfl : LipschitzWith L (fun x : boxBoundary m => f (v, x)) :=
    LipschitzWith.of_dist_le_mul fun x y => hblip x.val y.val x.property y.property
  have hface (x : Fin m → ℝ) (hx : x ∈ sphere (boxCenter m) (1 / 2)) :
      x ∈ boxBoundary m := boxBoundary_eq_sphere m ▸ hx
  refine ⟨fun z => ?_, fun x y _ _ => ?_⟩
  · have hgrid := gridPoint_mem (fun i => hKpos.trans_le (ha i).1) z
    rw [boxBoundary_eq_sphere] at hgrid
    change radialFill (boxCenter m) (1 / 2) (pole v) (fun x => b (v, x)) (gridPoint z.val) = v z
    rw [radialFill_eq _ (by norm_num) _ _ hgrid, hbgrid]
  · exact radialFill_dist (boxCenter m) (by norm_num) L.coe_nonneg (pole v)
      (fun x => b (v, x)) (fun x y hx hy => hblip x y (hface x hx) (hface y hy))
      hε ((min_le_right δ 1).trans (by norm_num))
      (fun u hu => (min_le_left δ 1).trans (hsep v hfl ⟨u, hface u hu⟩)) x y

end
end SigmaModel.CalFillContinuous

namespace SigmaModel

/-- Jointly measurable continuous filling of the unit box, P2:L4596–4602 and P2:L6209. -/
theorem CalFillContinuous.proof : CalFillContinuous.Stmt :=
  CalFillContinuous.proof_impl

end SigmaModel
