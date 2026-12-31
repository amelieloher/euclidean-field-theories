module

public import SigmaModel.Proofs.Point.Limit.Lifting
public import SigmaModel.Proofs.Model.Heat.Semigroup

/-! PointLocalHeatLimit, L7400, L7458–L7463, L7490–L7491, L7769–L7774.
The free-square heat approximation is passed to the periodic plane limit
using bounded marginal lifts and continuous tests dense in the free-square L². -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.PointLimit

private theorem lp_norm_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ q ∂μ, ‖f q‖ ≤ M) : ‖f‖ ≤ M := by
  rw [Lp.norm_def]
  apply ENNReal.toReal_le_of_le_ofReal hM
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable f) h

namespace SquareData

variable (D : SquareData)

local instance : IsProbabilityMeasure D.μ := D.probability

private theorem square_input (A : Finset (Site 0 0)) (hA : A ⊆ D.I)
    (F : Config A D.n → ℂ) (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ q, ‖F q‖ ≤ M) :
    ∃ fI : FunL2 D.ν, ‖fI‖ ≤ M ∧
      (D.lift fI =ᵐ[D.μ] F ∘ A.restrict) ∧
      ∀ R, D.Good R → D.liftR R fI =ᵐ[D.μR R] fun q => F (fun x => q (toTorus (R+3) x)) := by
  let F' (q : Config D.I D.n) := F (fun x => q ⟨x, hA x.2⟩)
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hm : MemLp F' 2 D.ν :=
    MemLp.of_bound hF'.aestronglyMeasurable M (.of_forall fun q => hbound _)
  let fI := hm.toLp F'
  have hae : fI =ᵐ[D.ν] F' := hm.coeFn_toLp
  have hb : ‖fI‖ ≤ M := lp_norm_bound fI hM (hae.mono fun q hq => hq ▸ hbound _)
  refine ⟨fI, hb, ?_, ?_⟩
  · have hp : Measure.QuasiMeasurePreserving D.I.restrict D.μ D.ν :=
      ⟨Finset.measurable_restrict _, Measure.absolutelyContinuous_of_le_smul D.map_le⟩
    exact (D.lift_ae fI).trans (hp.ae_eq_comp hae)
  · intro R hR
    have hp : Measure.QuasiMeasurePreserving (D.readR R) (D.μR R) D.ν :=
      ⟨D.readR_measurable R, Measure.absolutelyContinuous_of_le_smul (D.mapR_le hR)⟩
    refine (D.liftR_ae hR fI).trans ?_
    filter_upwards [hp.ae_eq_comp hae] with q hq
    exact hq

private theorem supportR (A : Finset (Site 0 0)) (F : Config A D.n → ℂ)
    (hF : Measurable F) (R : ℕ) (f : FunL2 (D.μR R))
    (hf : f =ᵐ[D.μR R] fun q => F (fun x => q (toTorus (R+3) x))) :
    RangeSupported (A.image (toTorus (R+3))) f := by
  let F' (q : Config (A.image (toTorus (R+3))) D.n) :=
    F (fun x => q ⟨toTorus (R+3) x, Finset.mem_image_of_mem _ x.2⟩)
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  exact ⟨F', hF', hf⟩

private theorem lift_heatR {R : ℕ} (h : D.Good R) (fI : FunL2 D.ν) (τ : ℝ) :
    let J := lpPull (E := ℂ) (configEquiv (D.equivR h)) (D.preservingR h)
    let fIR := J.symm fI
    D.liftR R (heat D.ν τ fI) =ᵐ[D.μR R]
      fun q => heat (rangeFreeLaw D.β (D.IR R)) τ fIR ((D.IR R).restrict q) := by
  dsimp only
  let J := lpPull (E := ℂ) (configEquiv (D.equivR h)) (D.preservingR h)
  have hprob : IsProbabilityMeasure (rangeFreeLaw (n := D.n) D.β (D.IR R)) :=
    free_probability (by have := D.hn; omega) _ _
  have hclosed := free_closed (n := D.n) (by have := D.hn; omega) D.β (D.IR R)
  have he := heat_pull (D.equivR h) (D.preservingR h) hclosed τ (J.symm fI)
  change J (heat (rangeFreeLaw D.β (D.IR R)) τ (J.symm fI)) =
    heat D.ν τ (J (J.symm fI)) at he
  rw [J.apply_symm_apply] at he
  rw [← he]
  exact D.liftR_ae_torus h _

private theorem uniform_free_pairing (D : SquareData) (fI gI : FunL2 D.ν)
    (T δ : ℝ) (hδ : 0 < δ) : ∀ᶠ R in atTop, ∀ τ ∈ Set.Icc 0 T,
      ‖⟪D.liftR R gI, D.liftR R (heat D.ν τ fI)⟫_ℂ -
        ⟪D.lift gI, D.lift (heat D.ν τ fI)⟫_ℂ‖ ≤ δ := by
  have hclosed := free_closed (n := D.n) (by have := D.hn; omega) D.β D.I
  have hc := (ModelHeatSemigroup.proof D.ν hclosed).1 fI
  filter_upwards [D.pairing_uniform gI ((fun τ => heat D.ν τ fI) '' Set.Icc 0 T)
    (isCompact_Icc.image hc) δ hδ] with R hR
  exact fun τ hτ => hR _ ⟨τ, hτ, rfl⟩

end SquareData

private theorem pair_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g u v : E) {M a : ℝ} (hM : ‖g‖ ≤ M) (ha : ‖u-v‖ ≤ a) :
    ‖⟪g, u⟫_ℂ - ⟪g, v⟫_ℂ‖ ≤ M * a := by
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hM ha (norm_nonneg _) ((norm_nonneg _).trans hM))

end SigmaModel.PointLimit

namespace SigmaModel

open PointLimit

theorem PointLocalHeatLimit.proof_of (hApprox : PointFreeHeatApprox.Stmt) :
    PointLocalHeatLimit.Stmt := by
  intro n hn β hβ μ hprob hlim A F G hF hG hM f g hf hg fR gR hfR hgR T hT δ hδ
  classical
  obtain ⟨M₀, hM₀⟩ := hM
  let M := |M₀| + 1
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hFbound (r : Config A n) : ‖F r‖ ≤ M := by
    dsimp [M]
    linarith [hM₀ r, norm_nonneg (G r), le_abs_self M₀]
  have hGbound (r : Config A n) : ‖G r‖ ≤ M := by
    dsimp [M]
    linarith [hM₀ r, norm_nonneg (F r), le_abs_self M₀]
  obtain ⟨ε, hε, hεlim, hbox⟩ := hApprox β (T+1) (1/4) hβ (by linarith) (by norm_num)
  have hsmall : ∀ᶠ k : ℕ in atTop, ε (2*k+1) < δ / (3 * M^2) := by
    have ht : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
      tendsto_atTop_mono (fun k => by change k ≤ 2*k+1; omega) tendsto_id
    exact (hεlim.comp ht).eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk, hkε⟩ :=
    ((eventually_centered_collar A).and hsmall).exists
  let D : SquareData :=
    ⟨n, hn, β, hβ, μ, hprob, hlim, (-(k : ℤ), -(k : ℤ)), 2*k+1⟩
  have hcollar : RangeCollar A D.I ((1/4 : ℝ) * D.m) := by
    simpa only [D, SquareData.I, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hk
  have herr : M * (ε D.m * M) ≤ δ / 3 := by
    have he := (lt_div_iff₀ (by positivity : 0 < 3*M^2)).mp hkε
    change M * (ε (2*k+1) * M) ≤ δ / 3
    nlinarith only [he]
  obtain ⟨fI, hfI, hfIae, hfIRae⟩ :=
    D.square_input A hcollar.1 F hF hMpos.le hFbound
  obtain ⟨gI, hgI, hgIae, hgIRae⟩ :=
    D.square_input A hcollar.1 G hG hMpos.le hGbound
  have hfe : D.lift fI = f := Lp.ext (hfIae.trans hf.symm)
  have hge : D.lift gI = g := Lp.ext (hgIae.trans hg.symm)
  have hg_norm : ‖g‖ ≤ M :=
    lp_norm_bound g hMpos.le (hg.mono fun q hq => hq ▸ hGbound _)
  have hw : ∀ᶠ R in atTop, D.m+2 ≤ R+3 := eventually_ge_atTop D.m |>.mono
    (fun R hR => by omega)
  have hc := collar_image hcollar
  have hunif := D.uniform_free_pairing fI gI T (δ/3) (by positivity)
  filter_upwards [D.eventually_good, hw, hc, hunif] with R hR hwR hcR huR
  intro τ hτ
  have hcR' : RangeCollar (A.image (toTorus (R+3))) (D.IR R) ((1/4 : ℝ) * D.m) := by
    simpa only [D.eq_image] using hcR
  have hfRe : D.liftR R fI = fR R := Lp.ext ((hfIRae R hR).trans (hfR R).symm)
  have hgRe : D.liftR R gI = gR R := Lp.ext ((hgIRae R hR).trans (hgR R).symm)
  have : IsProbabilityMeasure (torusLaw β (R+3) (R+3) n) :=
    isProbabilityMeasure_torusLaw (by omega) β _ _
  have hgR_norm : ‖gR R‖ ≤ M :=
    lp_norm_bound (gR R) hMpos.le ((hgR R).mono fun q hq => hq ▸ hGbound _)
  have hs : RangeSupported A f := ⟨F, hF, hf⟩
  have hsR := D.supportR A F hF R (fR R) (hfR R)
  obtain ⟨v, hv, hnorm⟩ := hbox n 0 0 hn (Or.inl rfl) (Or.inl rfl) μ D.gibbs
    D.o D.m (Or.inl rfl) (Or.inl rfl) A hcollar f fI hs
    (hf.trans hfIae.symm |>.trans (D.lift_ae fI)) τ hτ.1 (by linarith [hτ.2])
  let J := lpPull (E := ℂ) (configEquiv (D.equivR hR)) (D.preservingR hR)
  let fIR := J.symm fI
  have hIR : ‖fIR‖ ≤ M := by simpa [fIR] using hfI
  have hfIR : fR R =ᵐ[D.μR R] fun q => fIR ((D.IR R).restrict q) := by
    have he := D.liftR_ae_torus hR fIR
    change D.liftR R (J (J.symm fI)) =ᵐ[D.μR R] _ at he
    rw [J.apply_symm_apply, hfRe] at he
    exact he
  obtain ⟨vR, hvR, hnormR⟩ := hbox n (R+3) (R+3) hn (Or.inr (by omega))
    (Or.inr (by omega)) (D.μR R) (D.gibbsR R) (toTorus (R+3) D.o) D.m
    (Or.inr hwR) (Or.inr hwR) _ hcR' (fR R) fIR hsR hfIR τ hτ.1 (by linarith [hτ.2])
  have he : v = D.lift (heat D.ν τ fI) :=
    Lp.ext (hv.trans (D.lift_ae _).symm)
  have heR : vR = D.liftR R (heat D.ν τ fI) :=
    Lp.ext (hvR.trans (D.lift_heatR hR fI τ).symm)
  have hp := pair_error g (heat μ τ f) v hg_norm
    (hnorm.trans (mul_le_mul_of_nonneg_left hfI (hε D.m)))
  have hpR := pair_error (gR R) (heat (D.μR R) τ (fR R)) vR hgR_norm
    (hnormR.trans (mul_le_mul_of_nonneg_left hIR (hε D.m)))
  have hmiddle := huR τ hτ
  rw [← he, ← heR, hge, hgRe] at hmiddle
  calc
    _ ≤ ‖⟪gR R, heat (D.μR R) τ (fR R)⟫_ℂ - ⟪gR R, vR⟫_ℂ‖ +
        ‖⟪gR R, vR⟫_ℂ - ⟪g, v⟫_ℂ‖ +
        ‖⟪g, v⟫_ℂ - ⟪g, heat μ τ f⟫_ℂ‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ ≤ δ := by
      rw [norm_sub_rev ⟪g, v⟫_ℂ]
      have hsum := add_le_add (add_le_add (hpR.trans herr) hmiddle) (hp.trans herr)
      exact hsum.trans (by linarith)

end SigmaModel

