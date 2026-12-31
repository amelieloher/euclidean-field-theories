module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Proofs.Cal.EntropyTransfer.Colouring
public import SigmaModel.Proofs.Tilt.Restore.Factor
public import SigmaModel.Proofs.Tilt.Restore.Geometry
public import SigmaModel.Proofs.Tilt.Restore.Error

/-!
# The average over the vertex windows of a square
For TiltTerminalRestore, P2:L5761–5767. The vertex windows deep inside the square are compared
with the windows restored by the vertex kernels, and these with the spin windows which the kernels
read. There are at most `4(u+10)h` other windows.
-/

public section

open SigmaModel.Tilt SigmaModel.Compact MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltTerminalRestore

/-- Colour the centres of a set so that windows of radius `u` of one colour are disjoint. -/
private theorem exists_window_colouring {R : ℕ} [NeZero R] (C : Finset (Site R R)) (u : ℕ) :
    ∃ col : C → Fin ((2 * (2 * u) + 1) ^ 2 + 1), ∀ a b, a ≠ b → col a = col b →
      Disjoint (Compact.neighbourhood {a.1} u) (Compact.neighbourhood {b.1} u) := by
  classical
  let G : SimpleGraph C :=
    { Adj := fun a b => a ≠ b ∧ siteDist a.1 b.1 ≤ 2 * u
      symm := ⟨fun a b h => ⟨h.1.symm, (Bg.PathGeometry.dist_comm _ _).trans_le h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hdeg : ∀ a, G.degree a ≤ (2 * (2 * u) + 1) ^ 2 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card_of_injOn Subtype.val (fun b hb => ?_)
      Subtype.val_injective.injOn) (CalEntropyTransfer.card_near_le a.1 (2 * u))
    have hb' : G.Adj a b := (G.mem_neighborFinset _ _).mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'.2⟩
  obtain ⟨col⟩ := ProbGraphColor.proof C G _ hdeg
  refine ⟨col, fun a b hab hc => Finset.disjoint_left.mpr fun z hza hzb => ?_⟩
  have h1 : siteDist z a.1 ≤ u := by simpa [Compact.neighbourhood] using hza
  have h2 : siteDist z b.1 ≤ u := by simpa [Compact.neighbourhood] using hzb
  have h := Bg.PathGeometry.dist_triangle a.1 z b.1
  rw [Bg.PathGeometry.dist_comm a.1 z] at h
  exact col.valid (show G.Adj a b from ⟨hab, by omega⟩) hc

private theorem isClosed_admissible {R K n : ℕ} (a₂ : ℝ) :
    IsClosed {q : Config (Site R R) n | Cal.outputAdmissible (K := K) a₂ q} := by
  have he : {q : Config (Site R R) n | Cal.outputAdmissible (K := K) a₂ q} =
      ⋂ e : Bond R, {q | chord q e ≤
        2 * (if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
          then 8 else a₂) / K} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Cal.outputAdmissible]
  rw [he]
  refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
  unfold chord
  fun_prop

variable {side K n : ℕ} [NeZero side] [NeZero (side / K)]

/-- One vertex window is compared with the restored window, and that with the spin window which
the kernels read. -/
private theorem window_le (hK : 0 < K) (a₂ : ℝ) (μ ρ : Measure (Cal.Vertices side K n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {F : Cal.Vertices side K n → Config (Site side side) n} (hF : Measurable F)
    (hadm : ∀ ω, Cal.outputAdmissible (K := K) a₂ (F ω))
    (back : Kernel (Config (Site side side) n) (Cal.Vertices side K n)) [IsMarkovKernel back]
    (site : Site (side / K) (side / K) → Kernel (Config (Site side side) n) (Cal.Vertex n))
    [∀ y, IsMarkovKernel (site y)]
    (hprod : ∀ q, back q = Measure.pi fun y => site y q)
    (hloc : ∀ y q q', Cal.outputAdmissible (K := K) a₂ q →
      Cal.outputAdmissible (K := K) a₂ q' →
      Set.EqOn q q' (Cal.incident (R := side) (K := K) y) → site y q = site y q')
    (hρ : back ∘ₘ ρ.map F = ρ) (x : Site (side / K) (side / K)) (u : ℕ) :
    Bg.tv (μ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
        (ρ.map (Cal.restrictField (Compact.neighbourhood {x} u))) ≤
      Bg.tv (μ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
          ((back ∘ₘ μ.map F).map (Cal.restrictField (Compact.neighbourhood {x} u))) +
        Bg.tv ((μ.map F).map (Cal.restrictField
            (Compact.neighbourhood {Cal.spinSite side K x} (K * (u + 8)))))
          ((ρ.map F).map (Cal.restrictField
            (Compact.neighbourhood {Cal.spinSite side K x} (K * (u + 8))))) := by
  classical
  set B := Compact.neighbourhood {x} u with hB
  set W := Compact.neighbourhood {Cal.spinSite side K x} (K * (u + 8)) with hW
  refine (Bg.TotalVariation.triangle _ ((back ∘ₘ μ.map F).map (Cal.restrictField B)) _).trans
    (add_le_add le_rfl ?_)
  have hres : Measurable (Cal.restrictField B : Cal.Vertices side K n → B → Cal.Vertex n) :=
    Measurable.of_eval fun y => measurable_pi_apply y.1
  have hr : Continuous
      (Cal.restrictField W : Config (Site side side) n → W → Sph n) :=
    continuous_pi fun y => continuous_apply y.1
  set S := {q : Config (Site side side) n | Cal.outputAdmissible (K := K) a₂ q} with hSdef
  have hS : IsClosed S := isClosed_admissible a₂
  have : IsMarkovKernel (back.map (Cal.restrictField B)) := Kernel.IsMarkovKernel.map _ hres
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ρ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hsupp (ν : Measure (Cal.Vertices side K n)) : (ν.map F) Sᶜ = 0 := by
    rw [Measure.map_apply hF hS.measurableSet.compl]
    have he : F ⁻¹' Sᶜ = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω (hadm ω)
    rw [he, measure_empty]
  have hfac : ∀ q ∈ S, ∀ q' ∈ S, Cal.restrictField W q = Cal.restrictField W q' →
      back.map (Cal.restrictField B) q = back.map (Cal.restrictField B) q' := by
    intro q hq q' hq' he
    have hsite : (fun y : B => site y.1 q) = fun y : B => site y.1 q' := by
      funext y
      refine hloc _ _ _ hq hq' fun v hv => ?_
      exact congrFun he ⟨v, incident_subset_window hK x y.1 u y.2 hv⟩
    have hblock (p : Config (Site side side) n) :
        ((back p).map (Cal.restrictField B)) = Measure.pi fun y : B => site y.1 p := by
      have h1 := map_pi_blocks (fun y => site y p) (fun _ : Unit => B)
        (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      have h2 := congrArg (Measure.map fun z : Unit → B → Cal.Vertex n => z ()) h1
      have hm : Measurable fun (ω : Cal.Vertices side K n) (_ : Unit) (y : B) => ω y.1 :=
        Measurable.of_eval fun _ => hres
      rw [Measure.map_map (measurable_pi_apply ()) hm, (measurePreserving_eval _ ()).map_eq] at h2
      rw [hprod]
      exact h2
    rw [Kernel.map_apply _ hres, Kernel.map_apply _ hres, hblock, hblock, hsite]
  have key := tv_comp_le_tv_map (back.map (Cal.restrictField B)) hr.measurable hS.measurableSet
    ((hS.isCompact.image hr).measurableSet) hfac (μ.map F) (ρ.map F) (hsupp μ) (hsupp ρ)
  have hρ' : ρ.map (Cal.restrictField B) =
      back.map (Cal.restrictField B) ∘ₘ ρ.map F := by
    conv_lhs => rw [← hρ]
    exact Measure.map_comp _ _ hres
  rw [Measure.map_comp _ _ hres, hρ']
  exact key

/-- The mean distance over the vertex windows of a square is bounded by the restoration error,
`K²` times the bound of the spin windows, and the share of the windows near the boundary. -/
theorem windowVariation_le (hK : 0 < K) (a₂ : ℝ) (μ ρ : Measure (Cal.Vertices side K n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {F : Cal.Vertices side K n → Config (Site side side) n} (hF : Measurable F)
    (hadm : ∀ ω, Cal.outputAdmissible (K := K) a₂ (F ω))
    (back : Kernel (Config (Site side side) n) (Cal.Vertices side K n)) [IsMarkovKernel back]
    (site : Site (side / K) (side / K) → Kernel (Config (Site side side) n) (Cal.Vertex n))
    [∀ y, IsMarkovKernel (site y)]
    (hprod : ∀ q, back q = Measure.pi fun y => site y q)
    (hloc : ∀ y q q', Cal.outputAdmissible (K := K) a₂ q →
      Cal.outputAdmissible (K := K) a₂ q' →
      Set.EqOn q q' (Cal.incident (R := side) (K := K) y) → site y q = site y q')
    (hjoint : ρ.map F ⊗ₘ back = ρ.map (fun ω => (F ω, ω)))
    (o : Site (side / K) (side / K)) (u h : ℕ) (hh : 0 < h) (hw : 2 * h ≤ side / K)
    {e : ℝ} (he : 0 ≤ e) (hkl : klDiv μ ρ ≤ ENNReal.ofReal (e * (h : ℝ) ^ 2))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hspin : ∑ x ∈ interiorCentres (square (Cal.spinSite side K o) (K * h)) (K * (u + 8)),
        Bg.tv ((μ.map F).map (Cal.restrictField (Compact.neighbourhood {x} (K * (u + 8)))))
          ((ρ.map F).map (Cal.restrictField (Compact.neighbourhood {x} (K * (u + 8))))) ≤
      ENNReal.ofReal δ * ((K * h : ℕ) : ℝ≥0∞) ^ 2) :
    windowVariation μ ρ (square o h) h u ≤
      ENNReal.ofReal (Real.sqrt (((2 * (2 * u) + 1) ^ 2 + 1 : ℕ) * e / 2)) +
        ENNReal.ofReal (δ * (K : ℝ) ^ 2) + ENNReal.ofReal (4 * ((u + 10 : ℕ) : ℝ) / h) := by
  classical
  have hρ : back ∘ₘ ρ.map F = ρ := by
    have h1 := congrArg Measure.snd hjoint
    rw [Measure.snd_compProd, Measure.snd_map_prodMk hF] at h1
    · exact h1.trans Measure.map_id
    · exact measurable_id
  set C := interiorCentres (square o h) u with hCdef
  have hCcard : C.card ≤ h ^ 2 := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, sq]
  obtain ⟨col, hcol⟩ := exists_window_colouring C u
  have herr := restore_error μ ρ hF back site hprod hjoint
    (fun x : C => Compact.neighbourhood {x.1} u) col hcol h hh (by rwa [Fintype.card_coe]) he hkl
  let t (x : Site (side / K) (side / K)) : ℝ≥0∞ :=
    Bg.tv (μ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
      (ρ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
  let d (x : Site (side / K) (side / K)) : ℝ≥0∞ :=
    Bg.tv (μ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
      ((back ∘ₘ μ.map F).map (Cal.restrictField (Compact.neighbourhood {x} u)))
  let w (z : Site side side) : ℝ≥0∞ :=
    Bg.tv ((μ.map F).map (Cal.restrictField (Compact.neighbourhood {z} (K * (u + 8)))))
      ((ρ.map F).map (Cal.restrictField (Compact.neighbourhood {z} (K * (u + 8)))))
  set M := u + 10 with hM
  set Deep := (Finset.Ico M (h - M) ×ˢ Finset.Ico M (h - M)).image
    (fun k => o + ((k.1 : ZMod (side / K)), (k.2 : ZMod (side / K)))) with hDeep
  have hdeep : ∀ x ∈ C.filter (· ∈ Deep), t x ≤ d x + w (Cal.spinSite side K x) := fun x _ =>
    window_le hK a₂ μ ρ hF hadm back site hprod hloc hρ x u
  have hwsum : ∑ x ∈ C.filter (· ∈ Deep), w (Cal.spinSite side K x) ≤
      ENNReal.ofReal δ * ((K * h : ℕ) : ℝ≥0∞) ^ 2 := by
    refine le_trans ?_ hspin
    rw [← Finset.sum_image (f := w) (g := Cal.spinSite side K) (spinSite_injective hK).injOn]
    refine Finset.sum_le_sum_of_subset fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hk
    exact spinSite_mem_interior hK o u h k.1 k.2 hw (by omega) (by omega) (by omega) (by omega)
  have hshallow : ((C.filter (· ∉ Deep)).card : ℝ≥0∞) ≤ ((4 * M * h : ℕ) : ℝ≥0∞) := by
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card fun x hx => ?_)
      (card_square_sdiff_deep o h M))
    rw [Finset.mem_filter] at hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
  have htv1 : ∀ x, t x ≤ 1 := fun x => by
    have hm : Measurable (Cal.restrictField (Compact.neighbourhood {x} u) :
        Cal.Vertices side K n → _ → Cal.Vertex n) :=
      Measurable.of_eval fun y => measurable_pi_apply y.1
    have : IsProbabilityMeasure (μ.map (Cal.restrictField (Compact.neighbourhood {x} u))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ρ.map (Cal.restrictField (Compact.neighbourhood {x} u))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact CalEntropyTransfer.tv_le_one_of_prob _ _
  have hsum : ∑ x ∈ C, t x ≤ (∑ x ∈ C, d x) +
      (ENNReal.ofReal δ * ((K * h : ℕ) : ℝ≥0∞) ^ 2 + ((4 * M * h : ℕ) : ℝ≥0∞)) := by
    have h1 : ∑ x ∈ C.filter (· ∈ Deep), t x ≤ (∑ x ∈ C.filter (· ∈ Deep), d x) +
        ∑ x ∈ C.filter (· ∈ Deep), w (Cal.spinSite side K x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hdeep
    have h2 : ∑ x ∈ C.filter (· ∉ Deep), t x ≤
        (∑ x ∈ C.filter (· ∉ Deep), d x) + ((C.filter (· ∉ Deep)).card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Nat.cast_one]
      exact (htv1 x).trans le_add_self
    rw [← Finset.sum_filter_add_sum_filter_not C (· ∈ Deep) t,
      ← Finset.sum_filter_add_sum_filter_not C (· ∈ Deep) d]
    exact (add_le_add (h1.trans (add_le_add le_rfl hwsum))
      (h2.trans (add_le_add le_rfl hshallow))).trans_eq (add_add_add_comm _ _ _ _)
  -- the three errors
  have hsq0 : ((h : ℝ≥0∞)) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hh.ne')
  have hsqt : ((h : ℝ≥0∞)) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have herr1 : (∑ x ∈ C, d x) / (h : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt (((2 * (2 * u) + 1) ^ 2 + 1 : ℕ) * e / 2)) := by
    rw [← Finset.sum_coe_sort C d]
    exact herr
  have herr2 : ENNReal.ofReal δ * ((K * h : ℕ) : ℝ≥0∞) ^ 2 / (h : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (δ * (K : ℝ) ^ 2) := by
    rw [Nat.cast_mul, mul_pow, ← mul_assoc, ENNReal.mul_div_cancel_right hsq0 hsqt,
      ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hδ]
  have herr3 : ((4 * M * h : ℕ) : ℝ≥0∞) / (h : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (4 * (M : ℝ) / h) := by
    rw [← ENNReal.ofReal_natCast (4 * M * h), ← ENNReal.ofReal_natCast h,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (pow_pos hh' 2)]
    congr 1
    push_cast
    field_simp
  change (∑ x ∈ C, t x) / (h : ℝ≥0∞) ^ 2 ≤ _
  refine (ENNReal.div_le_div_right hsum _).trans ?_
  rw [ENNReal.add_div, ENNReal.add_div, herr2, herr3, add_assoc]
  exact add_le_add herr1 le_rfl

end SigmaModel.TiltTerminalRestore
