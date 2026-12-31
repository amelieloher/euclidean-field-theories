module

public import KPZ.Defs.SHF.Flows
public import KPZ.Proofs.SHF.Polymer.ProductTests
public import Mathlib.MeasureTheory.Constructions.Pi
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Algebra.BigOperators.Fin

/-!
# Products of pieces of a flow: convergence in law of the integrals of compactly supported tests

Tool for Lemma 7.1 of the SHF paper (`paper-shf/sections/07-polymer.tex:39-45`): "By (T2) the
`m` random measures `𝒵_{t_0,t_1} dx dy` and `𝒵_{t_{i-1}+ς,t_i} dx dy` converge jointly in law, for
the vague topology on `ℝ⁴` … the product measure on `(ℝ⁴)^m` converges in law for the vague
topology."

For time intervals `I_1, …, I_r` (`s_i < t_i`) the product of the pieces of a flow is
`piecesMeasure Z I ω = ⊗_i Z_{s_i,t_i}(ω)` on `(ℝ² × ℝ²)^r`. The main result,
`fddTendsto_piecesIntegral`, says that if flows `Z^k` converge in law to `Z` (`FlowTendsto`, the
convergence of all finite families of pairings), the pieces of `Z` are locally finite and those of
`Z^k` almost surely so, then the integrals `∫ F d(⊗_i Z_{I_i})` of compactly supported continuous
`F`, for all tuples of intervals, converge in finite-dimensional law. Independence of the pieces
is not used.

Proof: the integral of a sum of product tests is a continuous function of finitely many pairings
(`exists_integral_repr`, Fubini), so these converge by the continuous mapping theorem
(`fddTendsto_of_repr`); a general `F` is approximated by such sums with an error at most
`ε ∏_i Z_{I_i}(χ)` (`exists_prodSpan_approx`), which is small in probability uniformly in `k`
because `∏_i Z^k_{I_i}(χ)` converges in law (`exists_tight`); and Billingsley's Theorem 3.2
(`fddTendsto_of_approx`) concludes.
-/

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.PolymerProof

variable {r : ℕ}

/-- A time interval `s < t`. -/
public abbrev TimeInterval := {p : ℝ × ℝ // p.1 < p.2}

/-- The product `⊗_i Z_{s_i,t_i}(ω)` of the pieces of a flow on the intervals `I_i`. -/
@[expose] public noncomputable def piecesMeasure {Ω : Type*} (Z : Flow Ω)
    (I : Fin r → TimeInterval) (ω : Ω) : Measure (Fin r → Plane × Plane) :=
  Measure.pi fun i => Z (I i).1.1 (I i).1.2 ω

/-- The indices of the integrals against products of pieces: the intervals and a continuous
compactly supported test on `(ℝ² × ℝ²)^r`. -/
public abbrev PiecesTest (r : ℕ) :=
  (Fin r → TimeInterval) ×
    {F : (Fin r → Plane × Plane) → ℝ // Continuous F ∧ HasCompactSupport F}

/-- `∫ F d(⊗_i Z_{I_i}(ω))`. -/
@[expose] public noncomputable def piecesIntegral {Ω : Type*} (Z : Flow Ω) (j : PiecesTest r)
    (ω : Ω) : ℝ :=
  ∫ z, j.2.1 z ∂(piecesMeasure Z j.1 ω)

/-- The flow test of the `i`-th interval with the test `f`. -/
@[expose] public def pieceTest (I : Fin r → TimeInterval) (p : Fin r × C_c(Plane × Plane, ℝ)) :
    FlowTest :=
  ⟨((I p.1).1.1, (I p.1).1.2, p.2), (I p.1).2⟩

section Repr

/-- **The integral of a sum of product tests is a continuous function of finitely many integrals
of the factors** (Fubini). -/
public theorem exists_integral_repr {G : (Fin r → Plane × Plane) → ℝ} (hG : G ∈ prodSpan r) :
    ∃ (n : ℕ) (q : Fin n → Fin r × C_c(Plane × Plane, ℝ)) (Ψ : (Fin n → ℝ) → ℝ),
      Continuous Ψ ∧ ∀ μ : Fin r → Measure (Plane × Plane), (∀ i, IsLocallyFiniteMeasure (μ i)) →
        ∫ z, G z ∂(Measure.pi μ) = Ψ (fun l => ∫ x, (q l).2 x ∂(μ (q l).1)) := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    refine ⟨r, fun l => (l, f l), fun v => ∏ l, v l,
      continuous_finsetProd _ fun l _ => continuous_apply l, fun μ hμ => ?_⟩
    have := hμ
    exact integral_fintype_prod_eq_prod (fun i x => f i x)
  | zero => exact ⟨0, Fin.elim0, fun _ => 0, continuous_const, fun μ _ => integral_zero _ _⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨n₁, q₁, Ψ₁, hΨ₁, h₁⟩ := ihx
    obtain ⟨n₂, q₂, Ψ₂, hΨ₂, h₂⟩ := ihy
    refine ⟨n₁ + n₂, Fin.append q₁ q₂,
      fun v => Ψ₁ (fun l => v (Fin.castAdd n₂ l)) + Ψ₂ (fun l => v (Fin.natAdd n₁ l)),
      (hΨ₁.comp (continuous_pi fun l => continuous_apply _)).add
        (hΨ₂.comp (continuous_pi fun l => continuous_apply _)), fun μ hμ => ?_⟩
    have := hμ
    have ix := continuous_and_hasCompactSupport_of_mem_prodSpan hx
    have iy := continuous_and_hasCompactSupport_of_mem_prodSpan hy
    simp only [Pi.add_apply]
    rw [integral_add (ix.1.integrable_of_hasCompactSupport ix.2)
      (iy.1.integrable_of_hasCompactSupport iy.2), h₁ μ hμ, h₂ μ hμ]
    simp only [Fin.append_left, Fin.append_right]
  | smul c x hx ih =>
    obtain ⟨n, q, Ψ, hΨ, h⟩ := ih
    refine ⟨n, q, fun v => c * Ψ v, continuous_const.mul hΨ, fun μ hμ => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, h μ hμ]

/-- The error bound: if `|F - G| ≤ ε ∏_i χ(z_i)`, then
`|∫ F d(⊗ μ_i) - ∫ G d(⊗ μ_i)| ≤ ε ∏_i ∫ χ dμ_i`. -/
public theorem abs_integral_sub_le {μ : Fin r → Measure (Plane × Plane)}
    [∀ i, IsLocallyFiniteMeasure (μ i)] {F G : (Fin r → Plane × Plane) → ℝ}
    (hF : Continuous F ∧ HasCompactSupport F) (hG : G ∈ prodSpan r)
    {χ : C_c(Plane × Plane, ℝ)} {ε : ℝ} (h : ∀ z, |F z - G z| ≤ ε * prodTest (fun _ => χ) z) :
    |∫ z, F z ∂(Measure.pi μ) - ∫ z, G z ∂(Measure.pi μ)| ≤ ε * ∏ i, ∫ x, χ x ∂(μ i) := by
  have iG := continuous_and_hasCompactSupport_of_mem_prodSpan hG
  have iχ := continuous_and_hasCompactSupport_of_mem_prodSpan (prodTest_mem_prodSpan
    (fun _ : Fin r => χ))
  have iχ' : Integrable (prodTest fun _ => χ) (Measure.pi μ) :=
    iχ.1.integrable_of_hasCompactSupport iχ.2
  rw [← integral_sub (hF.1.integrable_of_hasCompactSupport hF.2)
    (iG.1.integrable_of_hasCompactSupport iG.2)]
  have hb := norm_integral_le_of_norm_le
    (iχ'.const_mul ε) (Eventually.of_forall
      fun z => by rw [Real.norm_eq_abs]; exact h z)
  rw [Real.norm_eq_abs, integral_const_mul] at hb
  refine hb.trans_eq ?_
  congr 1
  exact integral_fintype_prod_eq_prod (fun _ x => χ x)

end Repr

section Law

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Continuous functions of finitely many coordinates converge in finite-dimensional law.** -/
public theorem fddTendsto_of_repr {J B : Type*} {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (n : B → ℕ) (q : ∀ b, Fin (n b) → J)
    (Ψ : ∀ b, (Fin (n b) → ℝ) → ℝ) (hΨ : ∀ b, Continuous (Ψ b)) :
    FddTendsto Pk (fun k b ω => Ψ b (fun l => X k (q b l) ω)) P
      (fun b ω => Ψ b (fun l => Y (q b l) ω)) := by
  intro N j
  let e : (Σ a : Fin N, Fin (n (j a))) ≃ Fin (∑ a : Fin N, n (j a)) := finSigmaFinEquiv
  let jt : Fin (∑ a : Fin N, n (j a)) → J := fun l => q (j (e.symm l).1) (e.symm l).2
  let Φ : (Fin (∑ a : Fin N, n (j a)) → ℝ) → (Fin N → ℝ) :=
    fun v a => Ψ (j a) (fun l => v (e ⟨a, l⟩))
  have hΦ : Continuous Φ :=
    continuous_pi fun a => (hΨ (j a)).comp (continuous_pi fun l => continuous_apply _)
  have key := (h _ jt).continuous_comp hΦ
  have he : ∀ a (l : Fin (n (j a))), jt (e ⟨a, l⟩) = q (j a) l := by
    intro a l
    show q (j (e.symm (e ⟨a, l⟩)).1) (e.symm (e ⟨a, l⟩)).2 = q (j a) l
    rw [Equiv.symm_apply_apply]
  have h1 : (fun k (ω : Ωk k) (a : Fin N) => Ψ (j a) (fun l => X k (q (j a) l) ω)) =
      fun k => Φ ∘ fun ω i => X k (jt i) ω := by
    funext k ω a
    simp only [Function.comp_apply, Φ, he]
  have h2 : (fun (ω : Ω) (a : Fin N) => Ψ (j a) (fun l => Y (q (j a) l) ω)) =
      Φ ∘ fun ω i => Y (jt i) ω := by
    funext ω a
    simp only [Function.comp_apply, Φ, he]
  change TendstoInDistribution
    (fun k (ω : Ωk k) (a : Fin N) => Ψ (j a) (fun l => X k (q (j a) l) ω))
    atTop (fun (ω : Ω) (a : Fin N) => Ψ (j a) (fun l => Y (q (j a) l) ω)) Pk P
  rw [h1, h2]
  exact key

/-- **Tightness of a sequence that converges in law**: for every `ε > 0` there is `R` with
`P_k[R ≤ W_k] ≤ ε` eventually. -/
public theorem exists_tight {W : ∀ k, Ωk k → ℝ} {W' : Ω → ℝ}
    (h : TendstoInDistribution W atTop W' Pk P) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ k in atTop, Pk k {ω | R ≤ W k ω} ≤ ENNReal.ofReal ε := by
  have hlim : Tendsto (fun n : ℕ => P.map W' (Set.Ici (n : ℝ))) atTop
      (𝓝 (P.map W' (⋂ n : ℕ, Set.Ici (n : ℝ)))) :=
    tendsto_measure_iInter_atTop (fun n => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Set.Ici_subset_Ici.2 (by exact_mod_cast hab)) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨n, ?_⟩
  have hls := KPZ.SHF.TendstoInDistribution.limsup_measure_preimage_closed_le h
    (isClosed_Ici (a := (n : ℝ)))
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Ici] at hn
  exact (eventually_lt_of_limsup_lt (hls.trans_lt hn)).mono fun k hk => hk.le

variable {Zk : ∀ k, Flow (Ωk k)} {Z : Flow Ω}

theorem aemeasurable_flowPairings (hconv : FlowTendsto Pk Zk P Z) (q : FlowTest) :
    (∀ k, AEMeasurable (flowPairings (Zk k) q) (Pk k)) ∧ AEMeasurable (flowPairings Z q) P := by
  have h := hconv 1 fun _ => q
  exact ⟨fun k => (measurable_pi_apply 0).comp_aemeasurable (h.forall_aemeasurable k),
    (measurable_pi_apply 0).comp_aemeasurable h.aemeasurable_limit⟩

theorem aemeasurable_repr {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {n : ℕ}
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ) {V : Fin n → Ω₀ → ℝ}
    (hV : ∀ l, AEMeasurable (V l) μ) : AEMeasurable (fun ω => Ψ (fun l => V l ω)) μ :=
  hΨ.measurable.comp_aemeasurable (AEMeasurable.of_eval hV)

/-- If `|X_M - Y| ≤ W/(M+1)` everywhere outside a null set, with `X_M` almost everywhere
measurable and `W` finite, then `Y` is almost everywhere measurable and `X_M → Y` in probability
in the form of `fddTendsto_of_approx`. -/
theorem approx_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ℕ → Ω₀ → ℝ} {Y W : Ω₀ → ℝ} (hX : ∀ M, AEMeasurable (X M) μ)
    (hle : ∀ᵐ ω ∂μ, ∀ M : ℕ, |X M ω - Y ω| ≤ 1 / (M + 1) * W ω) :
    AEMeasurable Y μ ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop,
      μ {ω | δ ≤ |X M ω - Y ω|} ≤ ENNReal.ofReal ε := by
  have htends : ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => X M ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hle] with ω hω
    have h0 : Tendsto (fun M : ℕ => 1 / ((M : ℝ) + 1) * W ω) atTop (𝓝 (0 * W ω)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h0
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun M => dist_nonneg) (fun M => ?_) h0)
    rw [Real.dist_eq]
    exact hω M
  have hY : AEMeasurable Y μ := aemeasurable_of_tendsto_metrizable_ae' hX htends
  refine ⟨hY, fun δ hδ ε hε => ?_⟩
  have hm := tendstoInMeasure_of_tendsto_ae (fun M => (hX M).aestronglyMeasurable) htends
  have := (tendsto_order.1 (tendstoInMeasure_iff_dist.1 hm δ hδ)).2 _ (ENNReal.ofReal_pos.2 hε)
  filter_upwards [this] with M hM
  simpa only [Real.dist_eq] using hM.le

/-- The error of the approximation, at a sample point where the pieces are locally finite. -/
theorem bound_repr {Ω₀ : Type*} (Z₀ : Flow Ω₀) (ω : Ω₀) (I : Fin r → TimeInterval)
    {F : (Fin r → Plane × Plane) → ℝ} (hF : Continuous F ∧ HasCompactSupport F)
    {G : (Fin r → Plane × Plane) → ℝ} (hG : G ∈ prodSpan r) {χ : C_c(Plane × Plane, ℝ)} {ε : ℝ}
    (hle : ∀ z, |F z - G z| ≤ ε * prodTest (fun _ => χ) z) {n : ℕ}
    {q : Fin n → Fin r × C_c(Plane × Plane, ℝ)} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ∀ μ : Fin r → Measure (Plane × Plane), (∀ i, IsLocallyFiniteMeasure (μ i)) →
      ∫ z, G z ∂(Measure.pi μ) = Ψ (fun l => ∫ x, (q l).2 x ∂(μ (q l).1)))
    (hlf : ∀ i, IsLocallyFiniteMeasure (Z₀ (I i).1.1 (I i).1.2 ω)) :
    |Ψ (fun l => flowPairings Z₀ (pieceTest I (q l)) ω) - ∫ z, F z ∂(piecesMeasure Z₀ I ω)| ≤
      ε * ∏ i, flowPairings Z₀ (pieceTest I (i, χ)) ω := by
  have e := hΨ (fun i => Z₀ (I i).1.1 (I i).1.2 ω) hlf
  have hb := abs_integral_sub_le (μ := fun i => Z₀ (I i).1.1 (I i).1.2 ω) hF hG hle
  have e' : Ψ (fun l => flowPairings Z₀ (pieceTest I (q l)) ω) =
      ∫ z, G z ∂(Measure.pi fun i => Z₀ (I i).1.1 (I i).1.2 ω) := e.symm
  rw [e', abs_sub_comm]
  exact hb

/-- A family converges in finite-dimensional law to itself. -/
public theorem fddTendsto_self {J : Type*} {Y : J → Ω → ℝ} (hY : ∀ j, AEMeasurable (Y j) P) :
    FddTendsto (fun _ : ℕ => P) (fun _ => Y) P Y := by
  intro n j
  have hm : AEMeasurable (fun ω (i : Fin n) => Y (j i) ω) P :=
    AEMeasurable.of_eval fun i => hY (j i)
  exact ⟨fun _ => hm, hm, tendsto_const_nhds⟩

/-- **Almost sure convergence on one space gives convergence in finite-dimensional law.** -/
public theorem fddTendsto_of_ae_tendsto {J : Type*} {X : ℕ → J → Ω → ℝ} {Y : J → Ω → ℝ}
    (hX : ∀ M j, AEMeasurable (X M j) P)
    (h : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun M => X M j ω) atTop (𝓝 (Y j ω))) :
    FddTendsto (fun _ : ℕ => P) X P Y := by
  have hY : ∀ j, AEMeasurable (Y j) P := fun j =>
    aemeasurable_of_tendsto_metrizable_ae' (fun M => hX M j) (h j)
  refine fddTendsto_of_approx (fun _ _ => Y) (fun _ => Y) X Y (fun _ => fddTendsto_self hY)
    (fddTendsto_self hY) ?_ hX
  intro j δ hδ ε hε
  refine Eventually.of_forall fun _ => ?_
  have hm := tendstoInMeasure_of_tendsto_ae (fun M => (hX M j).aestronglyMeasurable) (h j)
  filter_upwards [(tendsto_order.1 (tendstoInMeasure_iff_dist.1 hm δ hδ)).2 _
    (ENNReal.ofReal_pos.2 hε)] with M hM
  simpa only [Real.dist_eq, abs_sub_comm] using hM.le

/-- Reindexing a family that converges in finite-dimensional law. -/
public theorem FddTendsto.comp_index {J J' : Type*} {X : ∀ k, J → Ωk k → ℝ} {Y : J → Ω → ℝ}
    (h : FddTendsto Pk X P Y) (f : J' → J) :
    FddTendsto Pk (fun k j => X k (f j)) P (fun j => Y (f j)) :=
  fun n j => h n (f ∘ j)

/-- **The integrals of compactly supported continuous tests against products of pieces converge
in finite-dimensional law.** -/
public theorem fddTendsto_piecesIntegral (hconv : FlowTendsto Pk Zk P Z)
    (hZ : ∀ s t, s < t → ∀ ω, IsLocallyFiniteMeasure (Z s t ω))
    (hZk : ∀ k s t, s < t → ∀ᵐ ω ∂Pk k, IsLocallyFiniteMeasure (Zk k s t ω)) :
    FddTendsto Pk (fun k => piecesIntegral (Zk k) (r := r)) P (piecesIntegral Z) := by
  choose χ hχ0 hG using fun j : PiecesTest r => exists_prodSpan_approx j.2.2.1 j.2.2.2
  choose G hGmem hGle using fun (j : PiecesTest r) (M : ℕ) =>
    hG j (1 / ((M : ℝ) + 1)) (by positivity)
  choose n q Ψ hΨc hΨ using fun (j : PiecesTest r) (M : ℕ) => exists_integral_repr (hGmem j M)
  -- The approximations and the error bounds.
  set X : ℕ → ∀ k, PiecesTest r → Ωk k → ℝ := fun M k j ω =>
    Ψ j M (fun l => flowPairings (Zk k) (pieceTest j.1 (q j M l)) ω) with hXdef
  set X' : ℕ → PiecesTest r → Ω → ℝ := fun M j ω =>
    Ψ j M (fun l => flowPairings Z (pieceTest j.1 (q j M l)) ω) with hX'def
  set W : ∀ k, PiecesTest r → Ωk k → ℝ := fun k j ω =>
    ∏ i, flowPairings (Zk k) (pieceTest j.1 (i, χ j)) ω with hWdef
  set W' : PiecesTest r → Ω → ℝ := fun j ω => ∏ i, flowPairings Z (pieceTest j.1 (i, χ j)) ω
    with hW'def
  have hmeas := aemeasurable_flowPairings hconv
  have hXm : ∀ M k j, AEMeasurable (X M k j) (Pk k) := fun M k j =>
    aemeasurable_repr (hΨc j M) fun l => (hmeas _).1 k
  have hX'm : ∀ M j, AEMeasurable (X' M j) P := fun M j =>
    aemeasurable_repr (hΨc j M) fun l => (hmeas _).2
  have hlimit : ∀ j, AEMeasurable (piecesIntegral Z j) P ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M in atTop, P {ω | δ ≤ |X' M j ω - piecesIntegral Z j ω|} ≤ ENNReal.ofReal ε :=
    fun j => approx_of_le (W := W' j) (fun M => hX'm M j) (ae_of_all _ fun ω M =>
      bound_repr Z ω j.1 j.2.2 (hGmem j M) (hGle j M) (hΨ j M)
        (fun i => hZ _ _ (j.1 i).2 ω))
  have hlf : ∀ k (j : PiecesTest r), ∀ᵐ ω ∂Pk k,
      ∀ i, IsLocallyFiniteMeasure (Zk k (j.1 i).1.1 (j.1 i).1.2 ω) :=
    fun k j => ae_all_iff.2 fun i => hZk k _ _ (j.1 i).2
  have hprelimit : ∀ k j, AEMeasurable (piecesIntegral (Zk k) j) (Pk k) := fun k j =>
    (approx_of_le (W := W k j) (fun M => hXm M k j) (by
      filter_upwards [hlf k j] with ω hω
      exact fun M => bound_repr (Zk k) ω j.1 j.2.2 (hGmem j M) (hGle j M) (hΨ j M) hω)).1
  refine fddTendsto_of_approx X X' (fun k => piecesIntegral (Zk k)) (piecesIntegral Z)
    (fun M => fddTendsto_of_repr hconv (fun j => n j M) (fun j l => pieceTest j.1 (q j M l))
      (fun j => Ψ j M) (fun j => hΨc j M)) ?_ ?_ hprelimit
  · -- The approximations converge to the limit, on one space.
    refine fddTendsto_of_approx (fun _ _ => piecesIntegral Z) (fun _ => piecesIntegral Z) X'
      (piecesIntegral Z) (fun _ => fddTendsto_self fun j => (hlimit j).1)
      (fddTendsto_self fun j => (hlimit j).1) ?_ (fun M j => hX'm M j)
    intro j δ hδ ε hε
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [(hlimit j).2 δ hδ ε hε] with M hM
    simpa only [abs_sub_comm] using hM
  · intro j δ hδ ε hε
    have hW : TendstoInDistribution (fun k ω => W k j ω) atTop (fun ω => W' j ω) Pk P := by
      have h := (hconv r fun i => pieceTest j.1 (i, χ j)).continuous_comp
        (g := fun v : Fin r → ℝ => ∏ i, v i)
        (continuous_finsetProd _ fun i _ => continuous_apply i)
      exact h
    obtain ⟨R, hR⟩ := exists_tight hW hε
    have hM : ∀ᶠ M : ℕ in atTop, R ≤ δ * ((M : ℝ) + 1) := by
      have : Tendsto (fun M : ℕ => δ * ((M : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)
      exact this.eventually_ge_atTop R
    filter_upwards [hM] with M hMR
    filter_upwards [hR] with k hk
    refine le_trans (measure_mono_ae ?_) hk
    filter_upwards [hlf k j] with ω hω hδω
    have hb := bound_repr (Zk k) ω j.1 j.2.2 (hGmem j M) (hGle j M) (hΨ j M) hω
    have h1 : δ ≤ 1 / ((M : ℝ) + 1) * W k j ω := hδω.trans hb
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos] at h1
    linarith

end Law

end KPZ.SHF.PolymerProof
