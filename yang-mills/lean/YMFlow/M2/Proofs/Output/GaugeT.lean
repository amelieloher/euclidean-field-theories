module

public import YMFlow.M2.Proofs.Output.Compare
public import YMFlow.M2.Proofs.Output.Conj
import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.RJ1

/-!
# Coarse gauge transformations of the Laplace integral on a torus (Steps 1-3 of l.output, 08:252-285)

For a coarse gauge transformation `g` let `g̃` be its lift, constant on the cells (`liftG`). The change of
variables `U ↦ g̃U` preserves Haar measure and maps the integrand at `V` to the integrand at `gV` (gauge
invariance of the torus sums, `Q_gauge` and the class function `ρ`). So `I_ε(gV)` is the integral at `V` over
`{U : g̃U ∈ 𝒱_ε}`, which lies between `𝒱_{ε/2}` and `𝒱_{2ε}` when `|g(y)| ≤ ε/4` (`(g̃U)^𝒯 = g̃ U^𝒯`), and
by l.laplace (ii) `log I_ε(gV) - log I_ε(V) = O(e^{-c'β})`, uniformly in `g` (`log_close_gauge`). The paper's set
`Ṽ_ε(V)` is replaced by this region.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The lift of a coarse gauge transformation, constant on the cells `by + {0,…,b-1}⁴`. -/
def liftG (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) : Gauge (Torus (K.fineSide Lc)) N :=
  fun x => g (cellBase K.b x)

theorem liftG_coarse (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) (y : Pt (Torus Lc)) :
    liftG K g (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) y) = g y := by
  simp [liftG, Lib.Critical.cellBase_coarsePt]

theorem treeFix_liftG (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    treeFix K (gaugeAct (liftG K g) U) = gaugeAct (liftG K g) (treeFix K U) := by
  rw [treeFix_gaugeAct]
  congr 1
  funext x
  rw [liftG_coarse]
  rfl

theorem absSU_gauge_le (hN : 0 < N) (a T b : SU N) : absSU (a * T * b⁻¹) ≤ absSU T + absSU a + absSU b := by
  have e : a * T * b⁻¹ = (a * T * a⁻¹) * (a * b⁻¹) := by group
  rw [e]
  refine (Lib.Resolvent.absSU_mul hN _ _).trans ?_
  rw [Lib.Resolvent.absSU_conj]
  have := Lib.Resolvent.absSU_mul hN a b⁻¹
  rw [Lib.Resolvent.absSU_inv] at this
  linarith

theorem absSU_gauge_ge (hN : 0 < N) (a T b : SU N) : absSU T ≤ absSU (a * T * b⁻¹) + absSU a + absSU b := by
  have e : T = a⁻¹ * (a * T * b⁻¹) * b⁻¹⁻¹ := by group
  have := absSU_gauge_le hN a⁻¹ (a * T * b⁻¹) b⁻¹
  rw [Lib.Resolvent.absSU_inv, Lib.Resolvent.absSU_inv, ← e] at this
  exact this

/-- The region `{U : g̃U ∈ 𝒱_ε}`. -/
def regionG (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) (r : ℝ) :
    Set (Field (Torus (K.fineSide Lc)) (SU N)) :=
  {U | gaugeAct (liftG K g) U ∈ regionV K Lc r}

theorem regionG_sub (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) {δ r : ℝ}
    (hg : ∀ y, absSU (g y) ≤ δ) : regionG K g r ⊆ regionV K Lc (r + 2 * δ) := by
  have hN : 0 < N := by have := K.two_le_N; omega
  intro U hU e
  have h := hU e
  simp only [treeFix_liftG, gaugeAct] at h
  have := absSU_gauge_ge hN (liftG K g e.1) (treeFix K U e) (liftG K g e.tgt)
  linarith [hg (cellBase K.b e.1), hg (cellBase K.b e.tgt), show absSU (liftG K g e.1) ≤ δ from hg _,
    show absSU (liftG K g e.tgt) ≤ δ from hg _]

theorem sub_regionG (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) {δ r : ℝ}
    (hg : ∀ y, absSU (g y) ≤ δ) : regionV K Lc (r - 2 * δ) ⊆ regionG K g r := by
  have hN : 0 < N := by have := K.two_le_N; omega
  intro U hU e
  show absSU (treeFix K (gaugeAct (liftG K g) U) e) ≤ r
  simp only [treeFix_liftG, gaugeAct]
  have := absSU_gauge_le hN (liftG K g e.1) (treeFix K U e) (liftG K g e.tgt)
  linarith [hU e, show absSU (liftG K g e.1) ≤ δ from hg _, show absSU (liftG K g e.tgt) ≤ δ from hg _]

theorem isCoarseOne_conj (K : Construction N ε) {Lc : ℕ+} (a h : Gauge (Torus (K.fineSide Lc)) N)
    (hh : IsCoarseOneGauge K h) : IsCoarseOneGauge K (fun x => a x * h x * (a x)⁻¹) := by
  intro y
  simp [hh y]

theorem gaugeAct_gaugeAct {R : Type} [CommRing R] (a h : Gauge R N) (U : Field R (SU N)) :
    gaugeAct a (gaugeAct h U) = gaugeAct (fun x => a x * h x) U := by
  funext e
  simp only [gaugeAct]
  group

theorem regionG_gauge (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) (r : ℝ)
    (h : Gauge (Torus (K.fineSide Lc)) N) (hh : IsCoarseOneGauge K h) (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    U ∈ regionG K g r ↔ gaugeAct h U ∈ regionG K g r := by
  simp only [regionG, Set.mem_setOf_eq]
  have e : gaugeAct (liftG K g) (gaugeAct h U) =
      gaugeAct (fun x => liftG K g x * h x * (liftG K g x)⁻¹) (gaugeAct (liftG K g) U) := by
    rw [gaugeAct_gaugeAct, gaugeAct_gaugeAct]
    congr 1
    funext x
    group
  rw [e, mem_regionV_gauge K _ (isCoarseOne_conj K _ h hh)]

/-- The gauge transformation as a measurable equivalence. -/
def gaugeEquiv {L : ℕ+} (a : Gauge (Torus L) N) : Field (Torus L) (SU N) ≃ᵐ Field (Torus L) (SU N) where
  toFun := gaugeAct a
  invFun := gaugeAct fun x => (a x)⁻¹
  left_inv := fun U => by funext f; simp [gaugeAct, mul_assoc]
  right_inv := fun U => by funext f; simp [gaugeAct, mul_assoc]
  measurable_toFun := Lib.Misc.measurable_gaugeAct' a
  measurable_invFun := Lib.Misc.measurable_gaugeAct' (fun x => (a x)⁻¹)

theorem measurePreserving_gaugeAct {L : ℕ+} (a : Gauge (Torus L) N) :
    MeasurePreserving (gaugeEquiv a) (haarField L) (haarField L) := by
  have e : (⇑(gaugeEquiv a) : Field (Torus L) (SU N) → Field (Torus L) (SU N)) =
      fun U f => a f.1 * U f * (a f.tgt)⁻¹ := rfl
  refine ⟨(gaugeEquiv a).measurable, ?_⟩
  rw [e]
  unfold haarField
  exact Lib.Haar.haarField_map_lr Lib.Haar.Tree.map_mul_left_haar (@Lib.Haar.map_mul_right_haar _)
    (fun f : Link (Torus L) => a f.1) (fun f : Link (Torus L) => (a f.tgt)⁻¹)

theorem isLaplaceRegion_regionG (K : Construction N ε) {Lc : ℕ+} (g : Gauge (Torus Lc) N) {r : ℝ}
    (hr : 0 < r) (hr' : 2 * r ≤ K.δ₀ / 4) (hg : ∀ y, absSU (g y) ≤ r / 4) :
    IsLaplaceRegion K (2 * r) (r / 2) (regionG K g r) := by
  refine ⟨by linarith, by linarith, hr', ?_, ?_, ?_, regionG_gauge K g r⟩
  · exact (Lib.Misc.measurable_gaugeAct' (liftG K g)) (Lib.Critical.measurableSet_regionV K Lc r)
  · have := sub_regionG K g (r := r) hg
    have e : r - 2 * (r / 4) = r / 2 := by ring
    rwa [e] at this
  · refine (regionG_sub K g hg).trans fun U hU e => (hU e).trans ?_
    linarith

/-- `Q_e` of a gauge transform of a field with small plaquettes. -/
theorem qLocal_gaugeAct (K : Construction N ε) (Lc : ℕ+) (a : Gauge (Torus (K.fineSide Lc)) N)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (e : Link (Torus Lc)) :
    K.qLocal (gaugeAct a U) e =
      a (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) e.1) * K.qLocal U e *
        (a (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) e.tgt))⁻¹ := by
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have hG : ∀ p, absSU (hol (gaugeAct a U) p) ≤ K.δ₀ := fun p => by
    rw [Lib.Misc.hol_gaugeAct, Lib.Resolvent.absSU_conj]; exact hU p
  have fU : ∀ ω, K.Q h U ω e = K.qLocal U e := fun ω => K.Q_flat h _ ω e fun p _ => hU p
  have fG : ∀ ω, K.Q h (gaugeAct a U) ω e = K.qLocal (gaugeAct a U) e :=
    fun ω => K.Q_flat h _ ω e fun p _ => hG p
  have key := Lib.Misc.Q_gauge_pointwise K h a U e (fun ω ω' => by rw [fU, fU])
    (fun ω ω' => by rw [fG, fG]) (fun _ => 0)
  rwa [fG, fU] at key

theorem hol_small_of_regionV (K : Construction N ε) {Lc : ℕ+} {r : ℝ} (hr : 4 * r ≤ K.δ₀)
    {U : Field (Torus (K.fineSide Lc)) (SU N)} (hU : U ∈ regionV K Lc r) (p : Plaq (Torus (K.fineSide Lc))) :
    absSU (hol U p) ≤ K.δ₀ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have := (Lib.Resolvent.absSU_hol_le hN _ hU p).trans hr
  rwa [treeFix, Lib.Misc.hol_gaugeAct, Lib.Resolvent.absSU_conj] at this

/-- **The integrand is covariant.** -/
theorem integrandI_gauge (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ)
    {Lc : ℕ+} (g : Gauge (Torus Lc) N) (V : Field (Torus Lc) (SU N)) (U : Field (Torus (K.fineSide Lc)) (SU N))
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) :
    Lib.Critical.integrandI K W β (gaugeAct g V) (gaugeAct (liftG K g) U) = Lib.Critical.integrandI K W β V U := by
  have hs : ∀ h : Fin (q + 1), (W h).onTorus (gaugeAct (liftG K g) U) = (W h).onTorus U := fun h =>
    Lib.Critical.onTorus_gaugeAct _ _ _
  have hq : ∀ f, rho (gaugeAct g V f * (K.qLocal (gaugeAct (liftG K g) U) f)⁻¹) =
      rho (V f * (K.qLocal U f)⁻¹) := by
    intro f
    rw [qLocal_gaugeAct K Lc _ U hU f, liftG_coarse, liftG_coarse, ← Lib.SUChart.rho_conj (V f * (K.qLocal U f)⁻¹) (g f.1)]
    congr 1
    simp only [gaugeAct]
    group
  unfold Lib.Critical.integrandI torusPhi
  simp only [hs, hq]

/-- **`I_ε(gV)` is the integral at `V` over the region `regionG`.** -/
theorem Ieps_gauge (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (β : ℝ)
    {Lc : ℕ+} (g : Gauge (Torus Lc) N) {r δ : ℝ} (hδ : 4 * (r + 2 * δ) ≤ K.δ₀) (hg : ∀ y, absSU (g y) ≤ δ)
    (V : Field (Torus Lc) (SU N)) :
    Ieps K W β r (gaugeAct g V) = laplaceOn K W β (regionG K g r) V := by
  rw [Lib.Critical.Ieps_eq_integrandI]
  have hmp := measurePreserving_gaugeAct (liftG K g)
  rw [← hmp.setIntegral_preimage_emb (gaugeEquiv (liftG K g)).measurableEmbedding]
  have hR : MeasurableSet (regionG K g r) :=
    (Lib.Misc.measurable_gaugeAct' (liftG K g)) (Lib.Critical.measurableSet_regionV K Lc r)
  refine setIntegral_congr_fun hR fun U hU => ?_
  exact integrandI_gauge K W β g V U (hol_small_of_regionV K hδ (regionG_sub K g hg hU))

/-- **`log I_ε(gV) - log I_ε(V) = O(e^{-c'β})`**, uniformly in the small coarse gauge transformation `g`. -/
theorem log_close_gauge (K : Construction N ε) {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}
    {C₂ ε₀ : ℝ} (hreg : _root_.YMFlow.M2.Laplace.RegionBody K c Cj C₂ ε₀) (hε₀ : ε₀ ≤ K.δ₀ / 4)
    (hC₂ : SecondDerivBounds (W 0).toLocalTerms C₂) (Lc : ℕ+) {r : ℝ} (hr : 0 < r) (hr' : 2 * r ≤ ε₀)
    (r₀ : ℝ) :
    ∃ C c' β₀ : ℝ, 0 < c' ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : Field (Torus Lc) (Lie N), (∀ f, ‖B f‖ ≤ r₀) →
      ∀ g : Gauge (Torus Lc) N, (∀ y, absSU (g y) ≤ r / 4) →
        0 < Ieps K W β r (expField (β ^ (-(1 : ℝ) / 2) • B)) ∧
        |Real.log (Ieps K W β r (gaugeAct g (expField (β ^ (-(1 : ℝ) / 2) • B)))) -
          Real.log (Ieps K W β r (expField (β ^ (-(1 : ℝ) / 2) • B)))| ≤ C * Real.exp (-(c' * β)) := by
  obtain ⟨C, c', β₀, hc', hβ₀, h⟩ :=
    log_close_regions K hreg hC₂ Lc (by linarith : 0 < 2 * r) hr' r₀ (by linarith : 0 < r / 2)
  refine ⟨C, c', β₀, hc', hβ₀, fun β hβ B hB g hg => ?_⟩
  have hR := isLaplaceRegion_regionG K g hr (by linarith) hg
  have hV : IsLaplaceRegion K (2 * r) (r / 2) (regionV K Lc r) :=
    isLaplaceRegion_regionV K Lc (by linarith) (by linarith) (by linarith) (by linarith)
  have hδ : 4 * (r + 2 * (r / 4)) ≤ K.δ₀ := by linarith
  rw [Ieps_gauge K W β g hδ hg]
  obtain ⟨h1, h2⟩ := h (regionG K g r) (regionV K Lc r) hR hV β hβ B hB
  obtain ⟨h3, -⟩ := h (regionV K Lc r) (regionV K Lc r) hV hV β hβ B hB
  exact ⟨h3, h2⟩

end YMFlow.M2.Proofs.Output
