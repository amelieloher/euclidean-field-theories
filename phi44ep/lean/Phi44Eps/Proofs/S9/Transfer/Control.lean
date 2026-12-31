module

public import Phi44Eps.Proofs.S9.Transfer.Identities

/-!
# Families with a limit of the truncated sources

`Control ψ D T n N`: at the order `n` the family `T_r`, `r ∈ D`, is linear in the directions, it satisfies the bound `JetBound` with the power `N` of the diameter, its values are measurable functions of the source, and they are the limits of the values at the truncated sources
`ψ_j h`. The series `jetSeries` inherits these properties (`Control.measurable_series`, `Control.tendsto_series`).
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- A sequence of cutoff functions on the lattice. -/
structure IsCutSeq (ψ : ℕ → Site → ℝ) : Prop where
  mem : ∀ j x, ψ j x ∈ Set.Icc (0 : ℝ) 1
  finite : ∀ j, (ψ j).support.Finite
  eventually : ∀ x, ∀ᶠ j in atTop, ψ j x = 1

/-- The values at the functions `δ_x` are measurable functions of the source. -/
@[expose] def MeasAt (T : SourceJet) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (k : Ω → Field), (∀ x, Measurable fun ω => k ω x) → (∀ ω, IsSource (k ω)) → ∀ x : Fin n → Site, Measurable fun ω => T n (k ω) (deltas x)

structure Control (ψ : ℕ → Site → ℝ) (D : Set ℝ) (T : ℝ → SourceJet) (n N p : ℕ) : Prop where
  linear : ∀ r ∈ D, ∀ h, IsSource h → IsLinearAt (T r) n h
  bound : ∃ C : ℝ, ∀ r ∈ D, JetBound (T r) n N p C
  meas : ∀ r ∈ D, MeasAt (T r) n
  tendsto : ∀ r ∈ D, ∀ h, IsSource h → ∀ x : Fin n → Site, Tendsto (fun j => T r n (cutField (ψ j) h) (deltas x)) atTop (𝓝 (T r n h (deltas x)))

theorem one_le_diam {n : ℕ} (x : Fin n → Site) : 1 ≤ 1 + siteDiam x := le_add_of_nonneg_right Metric.diam_nonneg

theorem JetBound.mono {T : SourceJet} {n N N' p p' : ℕ} {C C' : ℝ} (h : JetBound T n N p C) (hN : N' ≤ N) (hp : p ≤ p') (hC : C ≤ C') : JetBound T n N' p' C' := by
  refine ⟨h.nonneg.trans hC, fun A hA k hk x i => (h.bound A hA k hk x i).trans ?_⟩
  have hD := one_le_diam x
  have hD0 := one_pos.trans_le hD
  have hw := siteWeight_pos (x i)
  have hA0 := one_pos.trans_le hA
  refine mul_le_mul (mul_le_mul hC (pow_le_pow_right₀ hA hp) (pow_nonneg hA0.le _) (h.nonneg.trans hC)) ?_ (mul_nonneg (pow_nonneg hw.le _) (inv_nonneg.2 (pow_nonneg hD0.le _))) (mul_nonneg (h.nonneg.trans hC) (pow_nonneg hA0.le _))
  exact mul_le_mul (pow_le_pow_right₀ (one_le_weight _) hp) (inv_anti₀ (pow_pos hD0 _) (pow_le_pow_right₀ hD hN)) (inv_nonneg.2 (pow_nonneg hD0.le _)) (pow_nonneg hw.le _)

theorem isSource_cutField {ψ : Site → ℝ} (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) {h : Field} (hh : IsSource h) : IsSource (cutField ψ h) := by
  obtain ⟨c, hc⟩ := hh
  refine ⟨c, fun x => ?_⟩
  rw [cutField, abs_mul, abs_of_nonneg (hψ x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hψ x).2).trans (hc x)

theorem abs_cutField_le {ψ : Site → ℝ} (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) (h : Field) (x : Site) : |cutField ψ h x| ≤ |h x| := by
  rw [cutField, abs_mul, abs_of_nonneg (hψ x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hψ x).2

theorem GrowsBy.cut {ψ : Site → ℝ} (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) {A : ℝ} {h : Field} (hh : GrowsBy A h) : GrowsBy A (cutField ψ h) := fun x => (abs_cutField_le hψ h x).trans (hh x)

theorem Slots.cut {ψ : Site → ℝ} (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1) {n g M : ℕ} {v : Fin n → Field} {a : Fin n → ℝ} {i₀ : Fin n} (hv : Slots v a g M i₀) : Slots (fun i => cutField ψ (v i)) a g M i₀ :=
  ⟨fun x => (abs_cutField_le hψ _ x).trans (hv.decay x), fun j x => (abs_cutField_le hψ _ x).trans (hv.growth j x)⟩

theorem IsCutSeq.tendsto {ψ : ℕ → Site → ℝ} (hψ : IsCutSeq ψ) (h : Field) (x : Site) : Tendsto (fun j => cutField (ψ j) h x) atTop (𝓝 (h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hψ.eventually x] with j hj
  rw [cutField, hj, one_mul]

/-- A series of measurable functions is measurable. -/
theorem measurable_tsum' {α ι : Type*} [Countable ι] [MeasurableSpace α] {f : ι → α → ℝ} (h1 : ∀ i, Measurable (f i)) (h2 : ∀ a, Summable fun i => f i a) : Measurable fun a => ∑' i, f i a :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) (f := fun s a => ∑ i ∈ s, f i a) (fun s => Finset.measurable_fun_sum s fun i _ => h1 i) (tendsto_pi_nhds.2 fun a => (h2 a).hasSum)

variable {ψ : ℕ → Site → ℝ} {D : Set ℝ} {T T' : ℝ → SourceJet} {n N p : ℕ}

theorem measurable_jetSeries {T : SourceJet} (hT : MeasAt T n) {Ω : Type} [MeasurableSpace Ω] {k : Ω → Field} {v : Fin n → Ω → Field} (hk : ∀ x, Measurable fun ω => k ω x) (hk' : ∀ ω, IsSource (k ω)) (hv : ∀ i x, Measurable fun ω => v i ω x)
    (hs : ∀ ω, Summable (jetTerm T (k ω) fun i => v i ω)) : Measurable fun ω => jetSeries T (k ω) fun i => v i ω :=
  measurable_tsum' (fun x => (Finset.measurable_fun_prod _ fun i _ => hv i (x i)).mul (hT Ω k hk hk' x)) hs

/-- The series at the truncated data converge. -/
theorem Control.tendsto_series (hψ : IsCutSeq ψ) (hT : Control ψ D T n N p) {r : ℝ} (hr : r ∈ D) {g M : ℕ} (he : Exponents n N p g M) {A : ℝ} (hA : 1 ≤ A) {k : Field} (hk : GrowsBy A k) {v : Fin n → Field} {a : Fin n → ℝ} {i₀ : Fin n} (hv : Slots v a g M i₀) :
    Tendsto (fun j => jetSeries (T r) (cutField (ψ j) k) fun i => cutField (ψ j) (v i)) atTop (𝓝 (jetSeries (T r) k v)) := by
  obtain ⟨C, hC⟩ := hT.bound
  exact tendsto_jetSeries (hC r hr) he hA (fun j => hk.cut (hψ.mem j)) (fun j => hv.cut (hψ.mem j)) (hT.tendsto r hr k (isSource_of_growsBy hk)) fun i x => hψ.tendsto (v i) x

theorem Control.mono (hT : Control ψ D T n N p) {N' p' : ℕ} (hN : N' ≤ N) (hp : p ≤ p') : Control ψ D T n N' p' :=
  ⟨hT.linear, hT.bound.imp fun _ hC r hr => (hC r hr).mono hN hp le_rfl, hT.meas, hT.tendsto⟩

theorem Control.add (hT : Control ψ D T n N p) (hT' : Control ψ D T' n N p) : Control ψ D (fun r l h q => T r l h q + T' r l h q) n N p := by
  obtain ⟨C, hC⟩ := hT.bound
  obtain ⟨C', hC'⟩ := hT'.bound
  refine ⟨fun r hr h hh q hq i u v a b hu hv => ?_, ⟨C + C', fun r hr => ⟨add_nonneg (hC r hr).nonneg (hC' r hr).nonneg, fun A hA h hh x i => ?_⟩⟩, fun r hr Ω _ k hk hk' x => ?_, fun r hr h hh x => ?_⟩
  · simp only [hT.linear r hr h hh q hq i u v a b hu hv, hT'.linear r hr h hh q hq i u v a b hu hv]
    ring
  · refine (abs_add_le _ _).trans ((add_le_add ((hC r hr).bound A hA h hh x i) ((hC' r hr).bound A hA h hh x i)).trans_eq ?_)
    ring
  · exact (hT.meas r hr Ω k hk hk' x).add (hT'.meas r hr Ω k hk hk' x)
  · exact (hT.tendsto r hr h hh x).add (hT'.tendsto r hr h hh x)

theorem Control.smul (hT : Control ψ D T n N p) {c : ℝ → ℝ} {c₀ : ℝ} (hc : ∀ r ∈ D, |c r| ≤ c₀) : Control ψ D (fun r l h q => c r * T r l h q) n N p := by
  obtain ⟨C, hC⟩ := hT.bound
  refine ⟨fun r hr h hh q hq i u v a b hu hv => ?_, ⟨c₀ * C, fun r hr => ⟨mul_nonneg ((abs_nonneg _).trans (hc r hr)) (hC r hr).nonneg, fun A hA h hh x i => ?_⟩⟩, fun r hr Ω _ k hk hk' x => ?_, fun r hr h hh x => ?_⟩
  · simp only [hT.linear r hr h hh q hq i u v a b hu hv]
    ring
  · rw [abs_mul]
    refine (mul_le_mul (hc r hr) ((hC r hr).bound A hA h hh x i) (abs_nonneg _) ((abs_nonneg _).trans (hc r hr))).trans_eq ?_
    ring
  · exact (hT.meas r hr Ω k hk hk' x).const_mul _
  · exact (hT.tendsto r hr h hh x).const_mul _

/-- A tame family of local functions is controlled. -/
theorem TameFamily.control {a b : ℝ} {n₀ : ℕ} (hψ : IsCutSeq ψ) (hT : TameFamily T a b n₀ N) (hl : ∀ r ∈ Set.Icc a b, ∀ h, IsSource h → ∀ x : Fin n → Site, Tendsto (fun j => T r n (cutField (ψ j) h) (deltas x)) atTop (𝓝 (T r n h (deltas x)))) (hn : 1 ≤ n) (hn' : n + 1 ≤ n₀)
    (hN : 4 * (n + 1) ≤ N) : ∃ p, Control ψ (Set.Icc a b) T n N p := by
  obtain ⟨p, hC⟩ := hT.bound n hn (by omega)
  refine ⟨p, fun r hr h hh => hT.linear hr hn hh, hC, fun r hr Ω _ k hk hk' x => ?_, hl⟩
  refine measurable_of_tendsto_metrizable (f := fun j ω => T r n (cutField (ψ j) (k ω)) (deltas x)) (fun j => ?_) (tendsto_pi_nhds.2 fun ω => hl r hr (k ω) (hk' ω) x)
  let Λ : Finset Site := (hψ.finite j).toFinset
  have hΛ : ∀ x, x ∉ Λ → ψ j x = 0 := fun x hx => by simpa [Λ] using hx
  have hs : Simple (l := 0) fun i => .inr (x i) := fun _ _ j => j.elim0
  have h1 := (good_jetFun (l := 0) (Λ := Λ) hT hn hn' hN hs).cont
  have h2 : Continuous (jetFun (l := 0) (Λ := Λ) (T r) n fun i => .inr (x i)) := h1.comp_continuous (f := fun z => (r, z)) (by fun_prop) fun z => ⟨hr, Set.mem_univ _⟩
  let z : Ω → Coord 0 Λ → ℝ := fun ω => state Λ (ψ j) (k ω) fun i => i.elim0
  have hz : Measurable z := by
    refine Measurable.of_eval fun p => ?_
    obtain ⟨_ | i, y⟩ := p
    · exact (hk y).const_mul _
    · exact i.elim0
  have e (ω : Ω) : T r n (cutField (ψ j) (k ω)) (deltas x) = jetFun (T r) n (fun i => .inr (x i)) (z ω) := by
    simp only [jetFun, z, embed_state_none hΛ]
    rfl
  simp only [e]
  exact h2.measurable.comp hz

end Phi44Eps.Proofs.Transfer
