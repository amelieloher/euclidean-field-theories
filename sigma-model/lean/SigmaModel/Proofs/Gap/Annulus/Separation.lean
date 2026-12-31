module

public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Entropy.Windows.MeasureDifference
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation

/-!
# GapAnnulus: variation across an annulus (l.gap.annulus, P2:L5902–5950)

The coupling through the openings (GapOpeningCoupling) is averaged over the walls `W`:
the law beyond the annulus is, up to the coupling error, a function of the wall values,
and the walls are nearly independent of the inner rectangle.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapAnnulus

/-- A test with values in `[0,1]` differs by at most the total variation. -/
private theorem lintegral_le_add_tv {Y : Type*} [MeasurableSpace Y] (α β : Measure Y)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {f : Y → ℝ≥0∞} (hf : ∀ y, f y ≤ 1)
    {c : ℝ≥0∞} (h : Bg.tv α β ≤ c) : ∫⁻ y, f y ∂α ≤ (∫⁻ y, f y ∂β) + c := by
  have hle : α ≤ β + (α - β) := by
    rw [← EntropyWindows.measure_add_sub_balance α β]
    exact Measure.le_add_right le_rfl
  calc ∫⁻ y, f y ∂α ≤ ∫⁻ y, f y ∂(β + (α - β)) := lintegral_mono' hle le_rfl
    _ = (∫⁻ y, f y ∂β) + ∫⁻ y, f y ∂(α - β) := lintegral_add_measure _ _ _
    _ ≤ (∫⁻ y, f y ∂β) + c := by
      gcongr
      calc ∫⁻ y, f y ∂(α - β) ≤ ∫⁻ _, 1 ∂(α - β) := lintegral_mono hf
        _ = (α - β) Set.univ := lintegral_one
        _ ≤ Bg.tv α β := EntropyWindows.measure_sub_univ_le_tv α β
        _ ≤ c := h

/-- Averaging step, P2:L5950. The walls `W` are nearly independent of `D`, and the law of
the coordinates `T` given `W ∪ P` nearly depends on the values on `W` only. -/
private theorem jointTV_le_of_walls {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (v : VertexLaw X) (hv : Bounded v) (D T W P : v.Sites) (hD : D ⊆ W ∪ P) {ε : ℝ≥0∞}
    (hW : jointTV v.law D W ≤ ε)
    (hK : ∀ q q' : v.Array, (∀ x ∈ W, q x = q' x) →
      Bg.tv (marginal (v.given (W ∪ P) q) T) (marginal (v.given (W ∪ P) q') T) ≤ ε) :
    jointTV v.law D T ≤ ε + ε := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨q₀⟩ : Nonempty v.Array := inferInstance
  have hμ := hv.isProbability_law
  have hRD : Measurable (fun q : v.Array => D.restrict q) := Finset.measurable_restrict D
  have hRT : Measurable (fun q : v.Array => T.restrict q) := Finset.measurable_restrict T
  have hRW : Measurable (fun q : v.Array => W.restrict q) := Finset.measurable_restrict W
  have hmD : marginal v.law D = v.law.map (fun q => D.restrict q) := rfl
  have hmT : marginal v.law T = v.law.map (fun q => T.restrict q) := rfl
  have hmW : marginal v.law W = v.law.map (fun q => W.restrict q) := rfl
  have : IsProbabilityMeasure (marginal v.law D) := by
    rw [hmD]; exact (Measure.isProbabilityMeasure_map_iff hRD.aemeasurable).mpr hμ
  have : IsProbabilityMeasure (marginal v.law T) := by
    rw [hmT]; exact (Measure.isProbabilityMeasure_map_iff hRT.aemeasurable).mpr hμ
  have : IsProbabilityMeasure (marginal v.law W) := by
    rw [hmW]; exact (Measure.isProbabilityMeasure_map_iff hRW.aemeasurable).mpr hμ
  have hpair : Measurable (fun q : v.Array => (D.restrict q, W.restrict q)) := hRD.prodMk hRW
  have : IsProbabilityMeasure (v.law.map (fun q => (D.restrict q, W.restrict q))) :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr hμ
  have hpairT : Measurable (fun q : v.Array => (D.restrict q, T.restrict q)) := hRD.prodMk hRT
  -- extension of wall values to a full array
  let ext : (W → X) → v.Array := fun b x => if h : x ∈ W then b ⟨x, h⟩ else x₀
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ W
    · have he : (fun b => ext b x) = fun b => b ⟨x, hx⟩ := funext fun b => by simp [ext, hx]
      rw [he]
      exact measurable_pi_apply _
    · have he : (fun b => ext b x) = fun _ => x₀ := funext fun b => by simp [ext, hx]
      rw [he]
      exact measurable_const
  have hG : ∀ q : v.Array, v.given W (ext (W.restrict q)) = v.given W q := by
    intro q
    refine hv.given_congr fun i hi => ?_
    simp [ext, hi]
  let G : Kernel ((D → X) × (W → X)) v.Array :=
    ⟨fun p => v.given W (ext p.2),
      (hv.measurable_given W).comp (hext.comp measurable_snd)⟩
  have : IsMarkovKernel G := ⟨fun p => hv.isProbability_given W (ext p.2)⟩
  -- the law from `∅` averaged over a finer prescription
  have htow : ∀ (s : v.Sites) (E : Set v.Array), MeasurableSet E →
      ∫⁻ q, v.given s q E ∂v.law = v.law E := by
    intro s E hE
    have := hv.lintegral_given (Finset.empty_subset s) q₀ hE
    rwa [given_empty v] at this
  -- the walls determine the law on `T` up to `ε`
  have hcmp : ∀ (q : v.Array) (B : Set (T → X)), MeasurableSet B →
      marginal (v.given (W ∪ P) q) T B ≤ marginal (v.given W q) T B + ε ∧
      marginal (v.given W q) T B ≤ marginal (v.given (W ∪ P) q) T B + ε := by
    intro q B hB
    have hE : MeasurableSet ((fun z : v.Array => T.restrict z) ⁻¹' B) := hRT hB
    have hm : ∀ z : v.Array, marginal (v.given (W ∪ P) z) T B =
        v.given (W ∪ P) z ((fun z : v.Array => T.restrict z) ⁻¹' B) :=
      fun z => Measure.map_apply hRT hB
    have hq : marginal (v.given W q) T B =
        ∫⁻ z, marginal (v.given (W ∪ P) z) T B ∂v.given W q := by
      have h1 : marginal (v.given W q) T B =
          v.given W q ((fun z : v.Array => T.restrict z) ⁻¹' B) := Measure.map_apply hRT hB
      rw [h1, ← hv.lintegral_given Finset.subset_union_left q hE]
      exact lintegral_congr fun z => (hm z).symm
    have := hv.isProbability_given W q
    have hae : ∀ᵐ z ∂v.given W q,
        marginal (v.given (W ∪ P) q) T B ≤ marginal (v.given (W ∪ P) z) T B + ε ∧
        marginal (v.given (W ∪ P) z) T B ≤ marginal (v.given (W ∪ P) q) T B + ε := by
      filter_upwards [hv.ae_given W q] with z hz
      exact Bg.TotalVariation.le_iff_event.mp (hK q z fun x hx => (hz x hx).symm) B hB
    have hmeas : Measurable (fun z => marginal (v.given (W ∪ P) z) T B) := by
      simp only [hm]
      exact (Measure.measurable_coe hE).comp (hv.measurable_given _)
    constructor
    · calc marginal (v.given (W ∪ P) q) T B
          = ∫⁻ _, marginal (v.given (W ∪ P) q) T B ∂v.given W q := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ z, marginal (v.given (W ∪ P) z) T B + ε ∂v.given W q :=
            lintegral_mono_ae (hae.mono fun _ h => h.1)
        _ = marginal (v.given W q) T B + ε := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
              mul_one, hq]
    · calc marginal (v.given W q) T B
          ≤ ∫⁻ _, marginal (v.given (W ∪ P) q) T B + ε ∂v.given W q := by
            rw [hq]; exact lintegral_mono_ae (hae.mono fun _ h => h.2)
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  refine Bg.TotalVariation.le_iff_event.mpr fun E hE => ?_
  -- sections of the event
  have hsec : ∀ a : D → X, MeasurableSet (Prod.mk a ⁻¹' E) :=
    fun a => measurable_prodMk_left hE
  let f : (D → X) × (W → X) → ℝ≥0∞ := fun p =>
    v.given W (ext p.2) {z | (p.1, T.restrict z) ∈ E}
  have hf : Measurable f := by
    have hS : MeasurableSet
        {pz : ((D → X) × (W → X)) × v.Array | (pz.1.1, T.restrict pz.2) ∈ E} :=
      (measurable_fst.fst.prodMk (hRT.comp measurable_snd)) hE
    exact Kernel.measurable_kernel_prodMk_left (κ := G) hS
  have hf1 : ∀ p, f p ≤ 1 := by
    intro p
    have := hv.isProbability_given W (ext p.2)
    exact prob_le_one
  have hfq : ∀ (a : D → X) (q : v.Array),
      f (a, W.restrict q) = marginal (v.given W q) T (Prod.mk a ⁻¹' E) := by
    intro a q
    simp only [f, hG]
    exact (Measure.map_apply hRT (hsec a)).symm
  have hfm : Measurable (fun q : v.Array => f (D.restrict q, W.restrict q)) := hf.comp hpair
  -- the joint law of `D` and `T` through the finer prescription
  have hjoint : v.law.map (fun q => (D.restrict q, T.restrict q)) E =
      ∫⁻ q, marginal (v.given (W ∪ P) q) T (Prod.mk (D.restrict q) ⁻¹' E) ∂v.law := by
    rw [Measure.map_apply hpairT hE, ← htow (W ∪ P) _ (hpairT hE)]
    refine lintegral_congr fun q => ?_
    have h1 : marginal (v.given (W ∪ P) q) T (Prod.mk (D.restrict q) ⁻¹' E) =
        v.given (W ∪ P) q ((fun z : v.Array => T.restrict z) ⁻¹' (Prod.mk (D.restrict q) ⁻¹' E)) :=
      Measure.map_apply hRT (hsec _)
    rw [h1]
    refine measure_congr ?_
    filter_upwards [hv.ae_given (W ∪ P) q] with z hz
    have hzq : D.restrict z = D.restrict q := funext fun x => hz x.1 (hD x.2)
    change ((D.restrict z, T.restrict z) ∈ E) = ((D.restrict q, T.restrict z) ∈ E)
    rw [hzq]
  -- the product of the marginals is the same test against the product of `D` and `W`
  have hprod : (marginal v.law D).prod (marginal v.law T) E =
      ∫⁻ p, f p ∂(marginal v.law D).prod (marginal v.law W) := by
    rw [Measure.prod_apply hE, lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun a => ?_
    have hfa : Measurable (fun b => f (a, b)) := hf.comp measurable_prodMk_left
    rw [hmW, lintegral_map hfa hRW, hmT, Measure.map_apply hRT (hsec a),
      ← htow W _ (hRT (hsec a))]
    refine lintegral_congr fun q => ?_
    rw [hfq]
    exact (Measure.map_apply hRT (hsec a)).symm
  have hind : ∫⁻ p, f p ∂(v.law.map (fun q => (D.restrict q, W.restrict q))) =
      ∫⁻ q, f (D.restrict q, W.restrict q) ∂v.law := lintegral_map hf hpair
  have hup : ∫⁻ q, marginal (v.given (W ∪ P) q) T (Prod.mk (D.restrict q) ⁻¹' E) ∂v.law ≤
      (∫⁻ q, f (D.restrict q, W.restrict q) ∂v.law) + ε := by
    calc _ ≤ ∫⁻ q, f (D.restrict q, W.restrict q) + ε ∂v.law :=
          lintegral_mono fun q => by
            rw [hfq]; exact (hcmp q _ (hsec _)).1
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
                    mul_one]
  have hdown : ∫⁻ q, f (D.restrict q, W.restrict q) ∂v.law ≤
      (∫⁻ q, marginal (v.given (W ∪ P) q) T (Prod.mk (D.restrict q) ⁻¹' E) ∂v.law) + ε := by
    calc _ ≤ ∫⁻ q, marginal (v.given (W ∪ P) q) T (Prod.mk (D.restrict q) ⁻¹' E) + ε ∂v.law :=
          lintegral_mono fun q => by
            rw [hfq]; exact (hcmp q _ (hsec _)).2
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
                    mul_one]
  have hW' : Bg.tv (v.law.map (fun q => (D.restrict q, W.restrict q)))
      ((marginal v.law D).prod (marginal v.law W)) ≤ ε := hW
  have h1 := lintegral_le_add_tv _ _ hf1 hW'
  have h2 := lintegral_le_add_tv _ _ hf1 (c := ε)
    (by rwa [Bg.TotalVariation.symm] : Bg.tv ((marginal v.law D).prod (marginal v.law W))
      (v.law.map (fun q => (D.restrict q, W.restrict q))) ≤ ε)
  rw [hjoint, hprod]
  rw [hind] at h1 h2
  constructor
  · exact hup.trans ((add_le_add h1 le_rfl).trans_eq (add_assoc _ _ _))
  · exact h2.trans ((add_le_add hdown le_rfl).trans_eq (add_assoc _ _ _))

/-- Rectangles only grow under a larger expansion in each coordinate. -/
private theorem sites_subset_shift {w : ℕ} (o : Site w w) {a b c d a' b' c' d' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c + a' ≤ c' + a) (hd : d + b' ≤ d' + b) :
    (Rectangle.sites ⟨o - ((a : ZMod w), (b : ZMod w)), c, d⟩) ⊆
      (Rectangle.sites ⟨o - ((a' : ZMod w), (b' : ZMod w)), c', d'⟩) := by
  intro x hx
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx ⊢
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hx
  refine ⟨i + (a' - a), j + (b' - b), ⟨by omega, by omega⟩, ?_⟩
  ext <;> simp [Nat.cast_sub ha, Nat.cast_sub hb] <;> ring

end GapAnnulus

/-- P2:L5902–5950. -/
theorem GapAnnulus.proof_of (coupling : GapOpeningCoupling.Stmt) : GapAnnulus.Stmt := by
  intro X _ _ F hreg hsel A α M hA hα hM
  obtain ⟨A₁, C, hA₁, hC, r₀, hr₀, hmain⟩ := coupling X F hreg hsel A α M hA hα hM
  obtain ⟨Cinc, cinc, _, _, hinc⟩ := hreg
  refine ⟨max (2 * C) ((r₀ : ℝ) ^ M), lt_max_of_lt_left (by linarith), ?_⟩
  intro j r hr D hD hw hlong
  have hv : GapAnnulus.Bounded (F j) := ⟨Cinc, (hinc j).2.1.1⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrM : (0 : ℝ) < (r : ℝ) ^ (-M) := Real.rpow_pos_of_pos hrpos _
  by_cases hbig : r₀ ≤ r
  · obtain ⟨hg, hW, hK⟩ := hmain j r hbig D hD hw hlong
    set u := r / 4 with hu
    set z := 3 * r / 4 with hz
    set g := ⌈A₁ * Real.log r⌉₊
    have huz : u ≤ z := by omega
    have hzr : z ≤ r := by omega
    have hsub : D.sites ⊆ openingWalls D u z g ∪ openingCore D u g := by
      refine subset_trans ?_ Finset.subset_union_right
      have := GapAnnulus.sites_subset_shift D.origin (a := 0) (b := 0) (c := D.width)
        (d := D.height) (a' := u + g) (b' := u) (c' := D.width + 2 * (u + g))
        (d' := D.height + 2 * u) (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
      have h0 : D.origin - (((0 : ℕ) : ZMod (F j).w), ((0 : ℕ) : ZMod (F j).w)) = D.origin := by
        ext <;> simp
      rw [h0] at this
      exact this
    have hT : Finset.univ \ (D.expand r).sites ⊆ Finset.univ \ (D.expand z).sites := by
      refine Finset.sdiff_subset_sdiff subset_rfl ?_
      exact GapAnnulus.sites_subset_shift D.origin hzr hzr (by omega) (by omega)
    have hres := GapAnnulus.jointTV_le_of_walls (F j) hv D.sites
      (Finset.univ \ (D.expand r).sites) (openingWalls D u z g) (openingCore D u g) hsub
      (ε := ENNReal.ofReal (C * (r : ℝ) ^ (-M))) hW (by
        intro q q' hqq
        refine le_trans ?_ (hK q q' hqq)
        have hm : Measurable (fun (f : (Finset.univ \ (D.expand z).sites : (F j).Sites) → X)
            (x : (Finset.univ \ (D.expand r).sites : (F j).Sites)) => f ⟨x.1, hT x.2⟩) :=
          measurable_pi_iff.mpr fun x => measurable_pi_apply _
        have hcomp : ∀ μ : Measure (F j).Array,
            marginal μ (Finset.univ \ (D.expand r).sites) =
              (marginal μ (Finset.univ \ (D.expand z).sites)).map
                (fun f x => f ⟨x.1, hT x.2⟩) := by
          intro μ
          rw [marginal, marginal, Measure.map_map hm (measurable_pi_iff.mpr fun x =>
            measurable_pi_apply _)]
          rfl
        rw [hcomp, hcomp]
        exact Bg.TotalVariation.map _ _ hm)
    refine hres.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (le_max_left (2 * C) ((r₀ : ℝ) ^ M)) hrM.le
    linarith
  · have hμ := hv.isProbability_law
    have h1 : jointTV (F j).law D.sites (Finset.univ \ (D.expand r).sites) ≤ 1 := by
      have hres : ∀ S : (F j).Sites, Measurable (fun q : (F j).Array => S.restrict q) :=
        fun S => Finset.measurable_restrict S
      have hm : ∀ S : (F j).Sites, IsProbabilityMeasure (marginal (F j).law S) :=
        fun S => (Measure.isProbabilityMeasure_map_iff (hres S).aemeasurable).mpr hμ
      have := hm D.sites
      have := hm (Finset.univ \ (D.expand r).sites)
      have : IsProbabilityMeasure ((F j).law.map (fun q =>
          (D.sites.restrict q, (Finset.univ \ (D.expand r).sites).restrict q))) :=
        (Measure.isProbabilityMeasure_map_iff
          ((hres _).prodMk (hres _)).aemeasurable).mpr hμ
      exact Bg.TotalVariation.le_iff_event.mpr fun _ _ =>
        ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩
    refine h1.trans (ENNReal.one_le_ofReal.mpr ?_)
    have hle : (r : ℝ) ^ M ≤ (r₀ : ℝ) ^ M :=
      Real.rpow_le_rpow hrpos.le (by exact_mod_cast (not_le.mp hbig).le) (by linarith)
    calc (1 : ℝ) = (r : ℝ) ^ M * (r : ℝ) ^ (-M) := by
          rw [← Real.rpow_add hrpos, add_neg_cancel, Real.rpow_zero]
      _ ≤ max (2 * C) ((r₀ : ℝ) ^ M) * (r : ℝ) ^ (-M) :=
          mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) hrM.le

end SigmaModel
