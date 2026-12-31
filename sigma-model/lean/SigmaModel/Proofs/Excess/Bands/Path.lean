module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal
import all SigmaModel.Proofs.Excess.HilbertSchmidt.PathMarginal

/-! Split a retained path at a bridge and integrate the omitted rows, L7336–L7340. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CountBands

open ExcessHilbertSchmidt

noncomputable section

variable {X : Type*}

/-- The product of the internal transitions of a path. -/
def pathWeight {a : ℕ} (k : X × X → ℝ) (q : Fin (a + 1) → X) : ℝ :=
  ∏ i : Fin a, k (q i.castSucc, q i.succ)

/-- Separate the two parts of a finite sequence. -/
def splitPath [MeasurableSpace X] (m l : ℕ) :
    (Fin (m + l) → X) ≃ᵐ (Fin m → X) × (Fin l → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin l => X) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi _)

theorem splitPath_apply [MeasurableSpace X] {m l : ℕ} (q : Fin (m + l) → X) :
    splitPath m l q = (fun i => q (i.castAdd l), fun i => q (i.natAdd m)) := by
  apply Prod.ext
  · funext i
    change Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin l => X) finSumFinEquiv.symm
      q (Sum.inl i) = _
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin m ⊕ Fin l => X)
      finSumFinEquiv.symm q (finSumFinEquiv (Sum.inl i))
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    congr 1
  · funext i
    change Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin l => X) finSumFinEquiv.symm
      q (Sum.inr i) = _
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin m ⊕ Fin l => X)
      finSumFinEquiv.symm q (finSumFinEquiv (Sum.inr i))
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    congr 1

theorem splitPath_symm [MeasurableSpace X] {m l : ℕ}
    (p : (Fin m → X) × (Fin l → X)) :
    (splitPath m l).symm p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    have h := congrArg (fun q => q.1 j) ((splitPath m l).apply_symm_apply p)
    simpa only [splitPath_apply] using h
  · simp only [Fin.append_right]
    have h := congrArg (fun q => q.2 j) ((splitPath m l).apply_symm_apply p)
    simpa only [splitPath_apply] using h

theorem measurePreserving_splitPath [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (m l : ℕ) :
    MeasurePreserving (splitPath m l) (Measure.pi fun _ => μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin l => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin l => μ) finSumFinEquiv.symm)

private theorem pathWeight_append {a b : ℕ} (k : X × X → ℝ)
    (u : Fin (a + 1) → X) (v : Fin (b + 1) → X) :
    (∏ i : Fin (a + 1 + b),
      k (Fin.append u v (i.castSucc), Fin.append u v (i.succ))) =
      pathWeight k u * k (u (Fin.last a), v 0) * pathWeight k v := by
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl
      intro i _
      rw [show ((i.castSucc.castAdd b).castSucc : Fin (a + 1 + (b + 1))) =
          i.castSucc.castAdd (b + 1) by apply Fin.ext; rfl,
        show ((i.castSucc.castAdd b).succ : Fin (a + 1 + (b + 1))) =
          i.succ.castAdd (b + 1) by apply Fin.ext; rfl,
        Fin.append_left, Fin.append_left]
    · rw [show (((Fin.last a).castAdd b).castSucc :
            Fin (a + 1 + (b + 1))) = (Fin.last a).castAdd (b + 1) by apply Fin.ext; rfl,
        show (((Fin.last a).castAdd b).succ :
            Fin (a + 1 + (b + 1))) = (0 : Fin (b + 1)).natAdd (a + 1) by apply Fin.ext; rfl,
        Fin.append_left, Fin.append_right]
  · apply Finset.prod_congr rfl
    intro i _
    rw [show ((i.natAdd (a + 1)).castSucc :
            Fin (a + 1 + (b + 1))) = i.castSucc.natAdd (a + 1) by apply Fin.ext; rfl,
      show ((i.natAdd (a + 1)).succ :
            Fin (a + 1 + (b + 1))) = i.succ.natAdd (a + 1) by apply Fin.ext; simp; omega,
      Fin.append_right, Fin.append_right]

/-- Two path weights joined at their facing endpoints and weighted at the exterior endpoints. -/
def bridgeWeight {a b : ℕ} (k l : X × X → ℝ) (ψ : X → ℝ)
    (p : (Fin (a + 1) → X) × (Fin (b + 1) → X)) : ℝ :=
  pathWeight k p.1 * pathWeight k p.2 *
    (ψ (p.1 0) * l (p.1 (Fin.last a), p.2 0) * ψ (p.2 (Fin.last b)))

theorem continuous_bridgeWeight [TopologicalSpace X] {a b : ℕ} {k l : X × X → ℝ}
    {ψ : X → ℝ} (hk : Continuous k) (hl : Continuous l) (hψ : Continuous ψ) :
    Continuous (bridgeWeight (a := a) (b := b) k l ψ) := by
  unfold bridgeWeight pathWeight
  fun_prop

theorem bridgeWeight_nonneg {a b : ℕ} {k l : X × X → ℝ} {ψ : X → ℝ}
    (hk : ∀ p, 0 ≤ k p) (hl : ∀ p, 0 ≤ l p) (hψ : ∀ x, 0 ≤ ψ x)
    (p : (Fin (a + 1) → X) × (Fin (b + 1) → X)) :
    0 ≤ bridgeWeight k l ψ p := by
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hk _)
    (Finset.prod_nonneg fun _ _ => hk _))
    (mul_nonneg (mul_nonneg (hψ _) (hl _)) (hψ _))

theorem map_closedPath_split [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] {a b : ℕ} {k : X × X → ℝ} {ψ : X → ℝ}
    (hk : Continuous k) (hψ : Continuous ψ) :
    ((Measure.pi fun _ : Fin (a + 1 + b + 1) => μ).withDensity
      (fun q => ENNReal.ofReal (closedPath k (fun p => ψ p.1 * ψ p.2) q))).map
        (splitPath (a + 1) (b + 1)) =
    ((Measure.pi fun _ : Fin (a + 1) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight k k ψ p)) := by
  let e := splitPath (X := X) (a + 1) (b + 1)
  have he := measurePreserving_splitPath μ (a + 1) (b + 1)
  have hweight (p : (Fin (a + 1) → X) × (Fin (b + 1) → X)) :
      closedPath k (fun p => ψ p.1 * ψ p.2) (e.symm p) = bridgeWeight k k ψ p := by
    rw [show e.symm p = Fin.append p.1 p.2 from splitPath_symm p]
    unfold closedPath bridgeWeight
    change (∏ i : Fin (a + 1 + b),
      k (Fin.append p.1 p.2 i.castSucc, Fin.append p.1 p.2 i.succ)) * _ = _
    rw [pathWeight_append k p.1 p.2]
    have hlast : Fin.append p.1 p.2 (Fin.last (a + 1 + b)) = p.2 (Fin.last b) := by
      rw [show (Fin.last (a + 1 + b)) = (Fin.last b).natAdd (a + 1) by apply Fin.ext; rfl,
        Fin.append_right]
    have hzero : Fin.append p.1 p.2 0 = p.1 0 := by
      rw [show (0 : Fin (a + 1 + (b + 1))) = (0 : Fin (a + 1)).castAdd (b + 1) by rfl,
        Fin.append_left]
    change _ * (ψ (Fin.append p.1 p.2 (Fin.last (a + 1 + b))) *
      ψ (Fin.append p.1 p.2 0)) = _
    rw [hlast, hzero]
    ring
  let f := fun p => ENNReal.ofReal (bridgeWeight (a := a) (b := b) k k ψ p)
  have hf : Measurable f := (continuous_bridgeWeight hk hk hψ).measurable.ennreal_ofReal
  have hcomp : (fun q : Fin (a + 1 + b + 1) → X =>
      ENNReal.ofReal (closedPath k (fun p => ψ p.1 * ψ p.2) q)) =
      f ∘ e := by
    funext q
    change _ = ENNReal.ofReal (bridgeWeight k k ψ (e q))
    rw [← hweight, e.symm_apply_apply]
  change Measure.map e ((Measure.pi fun _ : Fin (a + 1 + b + 1) => μ).withDensity
    (fun q => ENNReal.ofReal (closedPath k (fun p => ψ p.1 * ψ p.2) q))) = _
  rw [hcomp]
  exact Bg.LawTower.map_withDensity_comp he hf

/-- Marginalizing one factor of a product density can be done section by section. -/
theorem map_prod_density_sections {U V W : Type*}
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (ρ : Measure U) (σ : Measure V) (ν : Measure W)
    [SFinite ρ] [SFinite σ] [SFinite ν] {f : U → V} (hf : Measurable f)
    {F : U × W → ℝ≥0∞} {G : V × W → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    (h : ∀ y, (ρ.withDensity (fun x => F (x, y))).map f =
      σ.withDensity (fun x => G (x, y))) :
    ((ρ.prod ν).withDensity F).map (Prod.map f id) = (σ.prod ν).withDensity G := by
  ext s hs
  have hm : Measurable (Prod.map f (id : W → W)) := hf.prodMap measurable_id
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    lintegral_prod_symm' _ (hF.indicator (hm hs)),
    lintegral_prod_symm' _ (hG.indicator hs)]
  apply lintegral_congr
  intro y
  let t := (fun x : V => (x, y)) ⁻¹' s
  have ht : MeasurableSet t := (measurable_id.prodMk measurable_const) hs
  have hval := congrArg (fun m : Measure V => m t) (h y)
  rw [Measure.map_apply hf ht, withDensity_apply _ (hf ht), withDensity_apply _ ht,
    ← lintegral_indicator (hf ht), ← lintegral_indicator ht] at hval
  exact hval

section Bridge

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem section_bridge {a b : ℕ} (k l : X × X → ℝ) (ψ : X → ℝ)
    (v : Fin (b + 1) → X) (u : Fin (a + 1) → X) :
    bridgeWeight k l ψ (u, v) =
      closedPath k (fun p => ψ p.2 * l (p.1, v 0) *
        (pathWeight k v * ψ (v (Fin.last b)))) u := by
  unfold bridgeWeight closedPath pathWeight
  ring

private theorem map_bridge_dropLast {a b : ℕ} {k l : X × X → ℝ} {ψ : X → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hψ : Continuous ψ)
    (hk₀ : ∀ p, 0 ≤ k p) (hl₀ : ∀ p, 0 ≤ l p) (hψ₀ : ∀ x, 0 ≤ ψ x) :
    (((Measure.pi fun _ : Fin (a + 2) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight k l ψ p))).map
      (Prod.map (fun q i => q i.castSucc) id) =
    ((Measure.pi fun _ : Fin (a + 1) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight k (composeRows μ k l) ψ p)) := by
  have hc : Continuous (composeRows μ k l) := by
    have h : Continuous (Function.uncurry fun (p : X × X) (y : X) =>
        k (p.1, y) * l (y, p.2)) := by fun_prop
    change Continuous (fun p : X × X => ∫ y, k (p.1, y) * l (y, p.2) ∂μ)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
  apply map_prod_density_sections _ _ _ (Measurable.of_eval fun _ => measurable_pi_apply _)
    (continuous_bridgeWeight hk hl hψ).measurable.ennreal_ofReal
    (continuous_bridgeWeight hk hc hψ).measurable.ennreal_ofReal
  intro v
  let L (p : X × X) := ψ p.2 * l (p.1, v 0) * (pathWeight k v * ψ (v (Fin.last b)))
  have hL : Continuous L := by unfold L; fun_prop
  have hL₀ (p : X × X) : 0 ≤ L p :=
    mul_nonneg (mul_nonneg (hψ₀ _) (hl₀ _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ => hk₀ _) (hψ₀ _))
  simp only [section_bridge]
  have hmap := map_dropLast (μ := μ) (a := a) hk hL hk₀ hL₀
  change ((Measure.pi fun _ : Fin (a + 2) => μ).withDensity
    (fun q => ENNReal.ofReal (closedPath k L q))).map _ = _
  rw [hmap]
  congr 1
  funext q
  congr 1
  unfold closedPath
  congr 1
  unfold composeRows L
  simp only [← mul_assoc, mul_comm (ψ (q 0)), ← integral_mul_const]

/-- Integrate the trailing rows of the first path into the bridge kernel. -/
theorem map_bridge_prefix (k : ℕ → X × X → ℝ) (hk : ∀ j, Continuous (k j))
    (hk₀ : ∀ j p, 0 ≤ k j p) (hstep : ∀ j, composeRows μ (k 0) (k j) = k (j + 1))
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (a b d j : ℕ) :
    (((Measure.pi fun _ : Fin (a + d + 1) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight (k 0) (k j) ψ p))).map
      (Prod.map (prefixRows (a := a) (by omega)) id) =
    ((Measure.pi fun _ : Fin (a + 1) => μ).prod
      (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
        (fun p => ENNReal.ofReal (bridgeWeight (k 0) (k (j + d)) ψ p)) := by
  induction d generalizing j with
  | zero =>
    have h : Prod.map (prefixRows (X := X) (a := a) (t := a + 0 + 1) (by omega))
        (id : (Fin (b + 1) → X) → _) = id := by
      funext p
      rfl
    rw [h, Measure.map_id]
    rfl
  | succ d ih =>
    let drop (q : Fin (a + d + 2) → X) (i : Fin (a + d + 1)) := q i.castSucc
    have hd : Measurable drop := Measurable.of_eval fun _ => measurable_pi_apply _
    have hcomp : Prod.map (prefixRows (a := a) (t := a + (d + 1) + 1) (by omega))
        (id : (Fin (b + 1) → X) → _) =
        Prod.map (prefixRows (a := a) (t := a + d + 1) (by omega)) id ∘
          Prod.map drop id := by
      funext p
      rfl
    rw [hcomp, ← Measure.map_map ((measurable_prefixRows _).prodMap measurable_id)
      (hd.prodMap measurable_id)]
    have hdrop := map_bridge_dropLast (μ := μ) (a := a + d) (b := b)
      (hk 0) (hk j) hψ (hk₀ 0) (hk₀ j) hψ₀
    rw [hstep j] at hdrop
    change Measure.map (Prod.map (prefixRows (a := a) (t := a + d + 1) (by omega)) id)
      (Measure.map (Prod.map drop id)
        (((Measure.pi fun _ : Fin (a + d + 2) => μ).prod
          (Measure.pi fun _ : Fin (b + 1) => μ)).withDensity
            (fun p => ENNReal.ofReal (bridgeWeight (k 0) (k j) ψ p)))) = _
    change Measure.map (Prod.map drop id) _ = _ at hdrop
    rw [hdrop]
    simpa only [Nat.add_right_comm j 1 d, Nat.add_assoc] using ih (j + 1)

end Bridge

end

end SigmaModel.CountBands



