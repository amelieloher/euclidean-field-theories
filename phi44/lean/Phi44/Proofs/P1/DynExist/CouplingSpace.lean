module

public import Phi44.Proofs.P1.DynExist.CouplingWindow
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import Phi44.Defs.P1.LatticeOps

/-!
# Initial fields of the tori as functions of the critical field and independent uniform variables

From the window couplings of `CouplingWindow`, a diagonal choice of windows, the disintegration of the couplings and the
representation of kernels by uniform variables, the initial fields `ψ_M = F_M(φ₀, u_M)` of the tori are functions of the given
field `φ₀` and of independent uniform variables `u_M`, have the Gibbs laws, and converge to `φ₀` in `L²` at every site
(Skorokhod's representation, line 4469 of the paper, without enlarging anything but the probability space by a product).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

/-- A coupling with first marginal `μ` is the law of `(x, f(x, u))` for a uniform variable `u` independent of `x`. -/
theorem exists_randomized_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (π : Measure (X × Y)) [IsProbabilityMeasure π] :
    ∃ f : X → I → Y, Measurable (Function.uncurry f) ∧
      (π.fst.prod (volume : Measure I)).map (fun q => (q.1, f q.1 q.2)) = π := by
  obtain ⟨f, hf, hfk⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval π.condKernel
  refine ⟨f, hf, ?_⟩
  have hm : Measurable fun q : X × I => (q.1, f q.1 q.2) := measurable_fst.prodMk hf
  conv_rhs => rw [← Measure.disintegrate π π.condKernel]
  ext S hS
  rw [Measure.map_apply hm hS, Measure.compProd_apply hS, Measure.prod_apply (hm hS)]
  refine lintegral_congr fun x => ?_
  have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
  rw [← hfk x, Measure.map_apply hfx (measurable_prodMk_left hS)]
  rfl

/-- A diagonal choice: if for every `r` the property `P M r` holds for large `M`, there is a sequence `R M → ∞` with `P M (R M)`
for large `M`. -/
theorem exists_diagonal (P : ℕ → ℕ → Prop) (h : ∀ r, ∀ᶠ M in atTop, P M r) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ᶠ M in atTop, P M (R M) := by
  classical
  choose N hN using fun r => eventually_atTop.mp (h r)
  let Q : ℕ → ℕ → Prop := fun M r => ∀ r' ≤ r, N r' ≤ M
  refine ⟨fun M => Nat.findGreatest (Q M) M, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun r => ?_
    refine eventually_atTop.mpr ⟨max r (∑ r' ∈ Finset.range (r + 1), N r'), fun M hM => ?_⟩
    refine Nat.le_findGreatest (le_trans (le_max_left _ _) hM) ?_
    intro r' hr'
    exact (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans hM)
  · refine eventually_atTop.mpr ⟨N 0, fun M hM => ?_⟩
    have h0 : Q M 0 := fun r' hr' => by
      have : r' = 0 := by omega
      subst this; exact hM
    have := Nat.findGreatest_spec (P := Q M) (Nat.zero_le M) h0
    exact hN _ _ (this _ le_rfl)

private theorem mem_box_mono {x : Site} {m n : ℕ} (h : m ≤ n) (hx : x ∈ box m) : x ∈ box n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro k
  have := hx k
  constructor <;> omega

private theorem exists_mem_box (x : Site) : ∃ n : ℕ, x ∈ box n := by
  refine ⟨∑ k, (x k).natAbs, ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have : (x k).natAbs ≤ ∑ k, (x k).natAbs :=
    Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

variable {Y : ℕ → Type*} [∀ M, MeasurableSpace (Y M)]

/-- **Initial fields of the tori.** Let `φ₀` have the law `μ`, to which laws `ν M` (read on `ℤ⁴` through `p M`) converge locally
with all moments. Then there are measurable maps `F M` such that `ψ_M = F M (φ₀, u_M)`, for independent uniform variables `u_M`
independent of everything on the given space, have the law `ν M` and converge to `φ₀` in `L²` at every site. -/
theorem exists_coupled_fields {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ₀ : Ω → Field} (hφ₀ : Measurable φ₀) {μ : Measure Field} [IsProbabilityMeasure μ] (hlaw : P.map φ₀ = μ)
    [∀ M, StandardBorelSpace (Y M)] [∀ M, Nonempty (Y M)] {ν : ∀ M, Measure (Y M)}
    [∀ M, IsProbabilityMeasure (ν M)] {p : ∀ M, Y M → Field} (hp : ∀ M, Measurable (p M))
    (hconv : ConvergesLocallyWithMoments (fun M => (ν M).map (p M)) μ) :
    ∃ F : ∀ M, Field → I → Y M, (∀ M, Measurable (Function.uncurry (F M))) ∧
      (∀ M, (P.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).map
        (fun q => F M (φ₀ q.1) (q.2 M)) = ν M) ∧
      ∀ x : Site, Tendsto (fun M => ∫⁻ q, ENNReal.ofReal ((φ₀ q.1 x - p M (F M (φ₀ q.1) (q.2 M)) x) ^ 2)
        ∂(P.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))) atTop (𝓝 0) := by
  classical
  set ρ : Measure (ℕ → I) := Measure.infinitePi fun _ => (volume : Measure I) with hρ
  let w : ∀ r : ℕ, Fin (box r).card → Site := fun r k => ((box r).equivFin.symm k : Site)
  have hwin : ∀ r : ℕ, ∀ᶠ M in atTop, ∃ π : Measure (Field × Y M), π.map Prod.fst = μ ∧ π.map Prod.snd = ν M ∧
      ∫⁻ z, ENNReal.ofReal (winCost (w r) z.1 (p M z.2)) ∂π ≤ ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r =>
    exists_window_coupling hp hconv (w r) (by positivity)
  obtain ⟨R, hR, hRM⟩ := exists_diagonal (fun M r => ∃ π : Measure (Field × Y M), π.map Prod.fst = μ ∧
    π.map Prod.snd = ν M ∧ ∫⁻ z, ENNReal.ofReal (winCost (w r) z.1 (p M z.2)) ∂π ≤
      ENNReal.ofReal (1 / ((r : ℝ) + 1))) hwin
  have hex : ∀ M, ∃ π : Measure (Field × Y M), π.map Prod.fst = μ ∧ π.map Prod.snd = ν M ∧
      ((∃ π' : Measure (Field × Y M), π'.map Prod.fst = μ ∧ π'.map Prod.snd = ν M ∧
        ∫⁻ z, ENNReal.ofReal (winCost (w (R M)) z.1 (p M z.2)) ∂π' ≤ ENNReal.ofReal (1 / ((R M : ℝ) + 1))) →
        ∫⁻ z, ENNReal.ofReal (winCost (w (R M)) z.1 (p M z.2)) ∂π ≤ ENNReal.ofReal (1 / ((R M : ℝ) + 1))) := by
    intro M
    by_cases h : ∃ π' : Measure (Field × Y M), π'.map Prod.fst = μ ∧ π'.map Prod.snd = ν M ∧
        ∫⁻ z, ENNReal.ofReal (winCost (w (R M)) z.1 (p M z.2)) ∂π' ≤ ENNReal.ofReal (1 / ((R M : ℝ) + 1))
    · obtain ⟨π', h1, h2, h3⟩ := h
      exact ⟨π', h1, h2, fun _ => h3⟩
    · refine ⟨μ.prod (ν M), ?_, ?_, fun h' => absurd h' h⟩
      · rw [Measure.map_fst_prod]; simp
      · rw [Measure.map_snd_prod]; simp
  choose π hπ1 hπ2 hπc using hex
  have hprob : ∀ M, IsProbabilityMeasure (π M) := fun M => ⟨by
    have := congrArg (fun m => m Set.univ) (hπ1 M)
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this⟩
  have hfst : ∀ M, (π M).fst = μ := hπ1
  have hrep := fun M => exists_randomized_map (π M)
  choose F hFm hFlaw using hrep
  have hQ : ∀ M, (P.prod ρ).map (fun q : Ω × (ℕ → I) => (φ₀ q.1, q.2 M)) = μ.prod (volume : Measure I) := by
    intro M
    have h1 := Measure.map_prod_map P ρ hφ₀ (measurable_pi_apply M)
    have h2 : ρ.map (fun v : ℕ → I => v M) = volume := (measurePreserving_eval_infinitePi _ M).map_eq
    rw [hlaw, h2] at h1
    exact h1.symm
  have hpair : ∀ M, (P.prod ρ).map (fun q : Ω × (ℕ → I) => (φ₀ q.1, F M (φ₀ q.1) (q.2 M))) = π M := by
    intro M
    have hg : Measurable fun q : Ω × (ℕ → I) => (φ₀ q.1, q.2 M) :=
      (hφ₀.comp measurable_fst).prodMk ((measurable_pi_apply M).comp measurable_snd)
    have hh : Measurable fun r : Field × I => (r.1, F M r.1 r.2) := measurable_fst.prodMk (hFm M)
    have := Measure.map_map hh hg (μ := P.prod ρ)
    rw [hQ M, ← hfst M] at this
    rw [← hFlaw M]
    exact this.symm
  refine ⟨F, hFm, fun M => ?_, fun x => ?_⟩
  · have hmeas : Measurable fun q : Ω × (ℕ → I) => (φ₀ q.1, F M (φ₀ q.1) (q.2 M)) :=
      (hφ₀.comp measurable_fst).prodMk ((hFm M).comp ((hφ₀.comp measurable_fst).prodMk
        ((measurable_pi_apply M).comp measurable_snd)))
    have := congrArg (fun m => m.map Prod.snd) (hpair M)
    rw [Measure.map_map measurable_snd hmeas, hπ2 M] at this
    exact this
  · -- convergence at the site `x`
    have hbound : ∀ᶠ M in atTop, ∫⁻ q, ENNReal.ofReal ((φ₀ q.1 x - p M (F M (φ₀ q.1) (q.2 M)) x) ^ 2) ∂(P.prod ρ)
        ≤ ENNReal.ofReal (1 / ((R M : ℝ) + 1)) := by
      obtain ⟨n₀, hn₀⟩ := exists_mem_box x
      filter_upwards [hRM, hR.eventually_ge_atTop n₀] with M hM hMn
      obtain ⟨π', h1, h2, h3⟩ := hM
      have hc := hπc M ⟨π', h1, h2, h3⟩
      have hxbox : x ∈ box (R M) := mem_box_mono hMn hn₀
      obtain ⟨k, hk⟩ : ∃ k, w (R M) k = x :=
        ⟨(box (R M)).equivFin ⟨x, hxbox⟩, by simp [w]⟩
      have hmeas : Measurable fun q : Ω × (ℕ → I) => (φ₀ q.1, F M (φ₀ q.1) (q.2 M)) :=
        (hφ₀.comp measurable_fst).prodMk ((hFm M).comp ((hφ₀.comp measurable_fst).prodMk
          ((measurable_pi_apply M).comp measurable_snd)))
      have hint : Measurable fun z : Field × Y M => ENNReal.ofReal ((z.1 x - p M z.2 x) ^ 2) := by
        refine ENNReal.measurable_ofReal.comp ?_
        have : Measurable fun z : Field × Y M => z.1 x - p M z.2 x :=
          ((measurable_pi_apply x).comp measurable_fst).sub ((measurable_pi_apply x).comp ((hp M).comp measurable_snd))
        exact this.pow_const 2
      calc ∫⁻ q, ENNReal.ofReal ((φ₀ q.1 x - p M (F M (φ₀ q.1) (q.2 M)) x) ^ 2) ∂(P.prod ρ)
          = ∫⁻ z, ENNReal.ofReal ((z.1 x - p M z.2 x) ^ 2) ∂(π M) := by
            rw [← hpair M, lintegral_map hint hmeas]
        _ ≤ ∫⁻ z, ENNReal.ofReal (winCost (w (R M)) z.1 (p M z.2)) ∂(π M) := by
            refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
            unfold winCost
            rw [← hk]
            exact Finset.single_le_sum (f := fun k => (z.1 (w (R M) k) - p M z.2 (w (R M) k)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        _ ≤ _ := hc
    have hlim : Tendsto (fun M => ENNReal.ofReal (1 / ((R M : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun M => ((R M : ℕ) : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hR)
      simp only [one_div]
      exact this.inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ => bot_le) hbound

end Phi44.Proofs.DynExist
