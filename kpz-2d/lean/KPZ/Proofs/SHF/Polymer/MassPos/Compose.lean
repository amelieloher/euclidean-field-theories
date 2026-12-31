module

public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Measurability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Chapman–Kolmogorov over several pieces

Source: `paper-shf/sections/07-polymer.tex:17` ("the numerator of the polymer has the total mass
`∬ p_b(x) p_b(y) Z^θ_{b,T-b}(dx,dy)`"), the identity behind it for the mollified flow:
`∫ ∏_{i} 𝒵_{t_i,t_{i+1}}(x_i,x_{i+1}) g(x_0, x_{m+1}) dx = ∬ 𝒵_{t_0,t_{m+1}}(x,y) g(x,y) dx dy`
(Chapman–Kolmogorov (e.ZP) iterated over the pieces; `03-junction.tex`, Section 3.5).

* `pieceKernel η d v ξ s t x y ω = 𝒵_{s,t}(x,y) = Π^{[s,t]}_{s,t}(x,y)`;
* `ae_ae_pieceKernel_compose`: almost surely, for almost every pair of ends,
  `𝒵_{s,t}(x,y) = ∫ 𝒵_{s,r}(x,z) 𝒵_{r,t}(z,y) dz` (Chapman–Kolmogorov, `chapmanKolmogorov`,
  holds for each `(x, y)` almost surely; Fubini exchanges the quantifiers);
* `ae_lintegral_prod_pieceKernel`: almost surely, for every measurable `g ≥ 0` on `ℝ² × ℝ²`,
  the identity above, in `[0, ∞]`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.PolymerProof.MassPos

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

variable (d v ξ) in
/-- The kernel `𝒵_{s,t}(x,y) = Π^{[s,t]}_{s,t}(x,y)` of one piece. -/
@[expose] noncomputable def pieceKernel (s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  transitionKernel η d v ξ (Icc s t) s t x y ω

omit [MeasurableSpace Ω] in
/-- The kernel depends on the active set only through its trace on `[s, t]`. -/
theorem transitionKernel_eq_of_inter {I J : Set ℝ} {s t : ℝ} (h : I ∩ Icc s t = J ∩ Icc s t)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω = transitionKernel η d v ξ J s t x y ω := by
  unfold transitionKernel
  rw [h]

theorem measurable_transitionKernel_uncurry (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    Measurable fun p : (Plane × Plane) × Ω => transitionKernel η d v ξ I s t p.1.1 p.1.2 p.2 :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 I hI).2.1

theorem measurable_pieceKernel_uncurry (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) :
    Measurable fun p : (Plane × Plane) × Ω => pieceKernel η d v ξ s t p.1.1 p.1.2 p.2 :=
  measurable_transitionKernel_uncurry η hξ hd hv measurableSet_Icc hst

theorem measurable_pieceKernel (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) (ω : Ω) {α : Type*} [MeasurableSpace α] {f g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => pieceKernel η d v ξ s t (f a) (g a) ω :=
  (measurable_pieceKernel_uncurry η hξ hd hv hst).comp
    (f := fun a => ((f a, g a), ω)) ((hf.prodMk hg).prodMk measurable_const)

/-- The right side of Chapman–Kolmogorov is measurable in the ends and the sample point. -/
theorem measurable_compose (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Set ℝ} (hI : MeasurableSet I) {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    Measurable fun p : (Plane × Plane) × Ω => ∫⁻ z, transitionKernel η d v ξ I s r p.1.1 z p.2 *
      transitionKernel η d v ξ I r t z p.1.2 p.2 := by
  have h1 := measurable_transitionKernel_uncurry η hξ hd hv hI hsr
  have h2 := measurable_transitionKernel_uncurry η hξ hd hv hI hrt
  refine Measurable.lintegral_prod_right' (f := fun q : ((Plane × Plane) × Ω) × Plane =>
    transitionKernel η d v ξ I s r q.1.1.1 q.2 q.1.2 *
      transitionKernel η d v ξ I r t q.2 q.1.1.2 q.1.2) ?_
  refine Measurable.mul ?_ ?_
  · exact h1.comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.1.1.1, q.2), q.1.2))
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  · exact h2.comp (f := fun q : ((Plane × Plane) × Ω) × Plane => ((q.2, q.1.1.2), q.1.2))
      ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))

/-- **Chapman–Kolmogorov for the pieces**, almost surely for almost every pair of ends. -/
theorem ae_ae_pieceKernel_compose (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂(volume : Measure (Plane × Plane)),
      pieceKernel η d v ξ s t w.1 w.2 ω =
        ∫⁻ z, pieceKernel η d v ξ s r w.1 z ω * pieceKernel η d v ξ r t z w.2 ω := by
  have hst : s < t := hsr.trans hrt
  set I := Icc s t with hIdef
  have hI : MeasurableSet I := measurableSet_Icc
  have hmeas : MeasurableSet {p : (Plane × Plane) × Ω |
      transitionKernel η d v ξ I s t p.1.1 p.1.2 p.2 =
        ∫⁻ z, transitionKernel η d v ξ I s r p.1.1 z p.2 *
          transitionKernel η d v ξ I r t z p.1.2 p.2} :=
    measurableSet_eq_fun (measurable_transitionKernel_uncurry η hξ hd hv hI hst)
      (measurable_compose η hξ hd hv hI hsr hrt)
  have h : ∀ᵐ w ∂(volume : Measure (Plane × Plane)), ∀ᵐ ω ∂P,
      transitionKernel η d v ξ I s t w.1 w.2 ω =
        ∫⁻ z, transitionKernel η d v ξ I s r w.1 z ω *
          transitionKernel η d v ξ I r t z w.2 ω :=
    Filter.Eventually.of_forall fun w =>
      Foundations.chapmanKolmogorov η d v ⊤ hd hv le_top Ω P ξ hξ I hI s r t hsr hrt w.1 w.2
  have h1 : I ∩ Icc s r = Icc s r ∩ Icc s r :=
    (inter_eq_right.2 (Icc_subset_Icc le_rfl hrt.le)).trans (inter_self _).symm
  have h2 : I ∩ Icc r t = Icc r t ∩ Icc r t :=
    (inter_eq_right.2 (Icc_subset_Icc hsr.le le_rfl)).trans (inter_self _).symm
  filter_upwards [(Measure.ae_ae_comm hmeas).1 h] with ω hω
  filter_upwards [hω] with w hw
  unfold pieceKernel
  rw [hw]
  refine lintegral_congr fun z => ?_
  rw [transitionKernel_eq_of_inter η h1, transitionKernel_eq_of_inter η h2]

/-- **Chapman–Kolmogorov over `m + 1` pieces**: almost surely, for every measurable `g ≥ 0`,
`∫ ∏_i 𝒵_{t_i,t_{i+1}}(x_i,x_{i+1}) g(x_0,x_{m+1}) dx = ∬ 𝒵_{t_0,t_{m+1}}(x,y) g(x,y) dx dy`. -/
theorem ae_lintegral_prod_pieceKernel (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) :
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t →
    ∀ᵐ ω ∂P, ∀ g : Plane × Plane → ℝ≥0∞, Measurable g →
      ∫⁻ x : Fin (m + 2) → Plane, (∏ i : Fin (m + 1),
          pieceKernel η d v ξ (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω) *
          g (x 0, x (Fin.last (m + 1))) =
        ∫⁻ w : Plane × Plane,
          pieceKernel η d v ξ (t 0) (t (Fin.last (m + 1))) w.1 w.2 ω * g w := by
  intro m
  induction m with
  | zero =>
    intro t _
    refine Filter.Eventually.of_forall fun ω g _ => ?_
    rw [← (volume_preserving_finTwoArrow Plane).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun x => ?_
    simp [MeasurableEquiv.finTwoArrow]
  | succ m ih =>
    intro t ht
    have ht' : StrictMono (Fin.init t) := fun a b hab =>
      ht (Fin.castSucc_lt_castSucc_iff.2 hab)
    set r := t (Fin.last (m + 1)).castSucc with hr
    set T := t (Fin.last (m + 2)) with hT
    have h0r : t 0 < r := ht (by
      rw [Fin.lt_def]
      simp)
    have hrT : r < T := ht (Fin.castSucc_lt_last _)
    filter_upwards [ih (Fin.init t) ht', ae_ae_pieceKernel_compose η hξ hd hv h0r hrT]
      with ω hω hck
    intro g hg
    have hk : ∀ {s u : ℝ}, s < u → ∀ {α : Type} [MeasurableSpace α] {f f' : α → Plane},
        Measurable f → Measurable f' →
          Measurable fun a => pieceKernel η d v ξ s u (f a) (f' a) ω :=
      fun hsu _ _ _ _ hf hf' => measurable_pieceKernel η hξ hd hv hsu ω hf hf'
    -- The integrand split at the last coordinate.
    set F : Plane → (Fin (m + 2) → Plane) → ℝ≥0∞ := fun y x' =>
      (∏ i : Fin (m + 1), pieceKernel η d v ξ (Fin.init t i.castSucc) (Fin.init t i.succ)
        (x' i.castSucc) (x' i.succ) ω) *
        (pieceKernel η d v ξ r T (x' (Fin.last (m + 1))) y ω * g (x' 0, y)) with hF
    have hFm : Measurable (Function.uncurry F) := by
      change Measurable fun p : Plane × (Fin (m + 2) → Plane) =>
        (∏ i : Fin (m + 1), pieceKernel η d v ξ (Fin.init t i.castSucc) (Fin.init t i.succ)
          (p.2 i.castSucc) (p.2 i.succ) ω) *
          (pieceKernel η d v ξ r T (p.2 (Fin.last (m + 1))) p.1 ω * g (p.2 0, p.1))
      have hp : ∀ j : Fin (m + 2), Measurable fun p : Plane × (Fin (m + 2) → Plane) => p.2 j :=
        fun j => (measurable_pi_apply j).comp measurable_snd
      refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
      · refine Finset.measurable_prod _ fun i _ => ?_
        exact hk (ht' (Fin.castSucc_lt_succ (i := i))) (hp _) (hp _)
      · exact hk (f := fun p : Plane × (Fin (m + 2) → Plane) => p.2 (Fin.last (m + 1)))
          (f' := Prod.fst) hrT (hp _) measurable_fst
      · exact hg.comp ((hp 0).prodMk measurable_fst)
    have e1 : ∫⁻ x : Fin (m + 1 + 2) → Plane, (∏ i : Fin (m + 1 + 1),
          pieceKernel η d v ξ (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω) *
          g (x 0, x (Fin.last (m + 1 + 1))) =
        ∫⁻ y, ∫⁻ x', F y x' := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1 + 2) => Plane)
        (Fin.last (m + 2))).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine (lintegral_congr fun p => ?_).trans (lintegral_prod (Function.uncurry F)
        hFm.aemeasurable)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.insertNth_last', Function.uncurry, hF]
      rw [Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ => Plane) p.2 p.1 0 = p.2 0 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      simp only [Fin.init, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h0,
        hr, hT]
      ring
    have hA : ∀ {α : Type} [MeasurableSpace α] {f f' : α → Plane}, Measurable f →
        Measurable f' → Measurable fun a => pieceKernel η d v ξ (t 0) r (f a) (f' a) ω :=
      fun hf hf' => hk h0r hf hf'
    have hB : ∀ {α : Type} [MeasurableSpace α] {f f' : α → Plane}, Measurable f →
        Measurable f' → Measurable fun a => pieceKernel η d v ξ r T (f a) (f' a) ω :=
      fun hf hf' => hk hrT hf hf'
    have e2 : ∀ y, ∫⁻ x', F y x' = ∫⁻ w : Plane × Plane,
        pieceKernel η d v ξ (t 0) r w.1 w.2 ω * (pieceKernel η d v ξ r T w.2 y ω * g (w.1, y)) := by
      intro y
      have hgy : Measurable fun w : Plane × Plane => pieceKernel η d v ξ r T w.2 y ω * g (w.1, y) :=
        (hB measurable_snd measurable_const).mul (hg.comp (measurable_fst.prodMk measurable_const))
      refine (hω _ hgy).trans ?_
      rw [show Fin.init t 0 = t 0 from congrArg t Fin.castSucc_zero]
      rfl
    have hm3 : Measurable fun q : (Plane × Plane) × Plane =>
        pieceKernel η d v ξ (t 0) r q.1.2 q.2 ω * (pieceKernel η d v ξ r T q.2 q.1.1 ω *
          g (q.1.2, q.1.1)) :=
      (hA (measurable_snd.comp measurable_fst) measurable_snd).mul
        ((hB measurable_snd (measurable_fst.comp measurable_fst)).mul
          (hg.comp ((measurable_snd.comp measurable_fst).prodMk
            (measurable_fst.comp measurable_fst))))
    have hck' : ∀ᵐ a, ∀ᵐ y, pieceKernel η d v ξ (t 0) T a y ω =
        ∫⁻ c, pieceKernel η d v ξ (t 0) r a c ω * pieceKernel η d v ξ r T c y ω :=
      Measure.ae_ae_of_ae_prod (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
        (by rw [← Measure.volume_eq_prod]; exact hck)
    rw [e1]
    calc ∫⁻ y, ∫⁻ x', F y x'
        = ∫⁻ y, ∫⁻ a, ∫⁻ c, pieceKernel η d v ξ (t 0) r a c ω *
            (pieceKernel η d v ξ r T c y ω * g (a, y)) := by
          refine lintegral_congr fun y => ?_
          rw [e2 y, Measure.volume_eq_prod]
          exact lintegral_prod _ ((hA measurable_fst measurable_snd).mul
            ((hB measurable_snd measurable_const).mul
              (hg.comp (measurable_fst.prodMk measurable_const)))).aemeasurable
      _ = ∫⁻ a, ∫⁻ y, ∫⁻ c, pieceKernel η d v ξ (t 0) r a c ω *
            (pieceKernel η d v ξ r T c y ω * g (a, y)) :=
          lintegral_lintegral_swap (hm3.lintegral_prod_right'
            (f := fun q : (Plane × Plane) × Plane => pieceKernel η d v ξ (t 0) r q.1.2 q.2 ω *
              (pieceKernel η d v ξ r T q.2 q.1.1 ω * g (q.1.2, q.1.1)))).aemeasurable
      _ = ∫⁻ a, ∫⁻ y, pieceKernel η d v ξ (t 0) T a y ω * g (a, y) := by
          refine lintegral_congr_ae (hck'.mono fun a ha => lintegral_congr_ae (ha.mono fun y hy => ?_))
          dsimp only
          have hm : Measurable fun c => pieceKernel η d v ξ (t 0) r a c ω *
              pieceKernel η d v ξ r T c y ω :=
            (hA measurable_const measurable_id).mul (hB measurable_id measurable_const)
          rw [hy, ← lintegral_mul_const _ hm]
          refine lintegral_congr fun c => ?_
          ring
      _ = ∫⁻ w : Plane × Plane, pieceKernel η d v ξ (t 0) T w.1 w.2 ω * g w := by
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod _ ((hk (h0r.trans hrT) measurable_fst
            measurable_snd).mul hg).aemeasurable).symm

end KPZ.SHF.PolymerProof.MassPos
