module

public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S1011.Free.Weak
import Phi44.Proofs.S1011.Free.Moments
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.MonotoneConvergence

/-! Compactness and uniqueness of the box limit (paper lines 2739–2748). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- The boxes exhaust the lattice monotonically. -/
theorem box_subset_of_le {m n : ℕ} (hmn : m ≤ n) : box m ⊆ box n := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have h : (m : ℤ) ≤ n := Int.ofNat_le.mpr hmn
  exact ⟨(neg_le_neg h).trans (hx i).1, (hx i).2.trans h⟩

private theorem eventually_mem_box (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
  have h : ∀ i : Fin 4, ∃ n : ℕ, |x i| ≤ n := fun i => exists_nat_ge (|x i|)
  choose bound hb using h
  refine (eventually_ge_atTop (Finset.univ.sup bound)).mono fun n hn => ?_
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : bound i ≤ n := (Finset.le_sup (f := bound) (Finset.mem_univ i)).trans hn
  exact abs_le.mp ((hb i).trans (Int.ofNat_le.mpr hi))

private theorem localPowers_test (s : Finset Site) (p : s →₀ ℕ) :
    Continuous (fun z : s → ℝ => ∏ i, z i ^ p i) ∧ PolyBounded (fun z => ∏ i : s, z i ^ p i) := by
  constructor
  · fun_prop
  · refine ⟨1, ∑ i, p i, fun z => ?_⟩
    rw [one_mul, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    exact (Finset.single_le_sum (f := fun j : s => |z j|)
      (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem localMoments_limit_exp {g lam : ℝ} {ν : Measure Field} {σ : ℕ → ℕ}
    (hprob : ∀ n, IsProbabilityMeasure (boxGibbs g lam n)) (hν : IsProbabilityMeasure ν)
    (hσ : Tendsto σ atTop atTop)
    (hlocal : ConvergesLocallyWithMoments (fun n => boxGibbs g lam (σ n)) ν)
    (C : ℝ)
    (hbound : ∀ (n : ℕ) (s : Finset Site), s ⊆ box n →
      ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂boxGibbs g lam n ≤
        ENNReal.ofReal (Real.exp (C * s.card))) (s : Finset Site) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂ν < ⊤ := by
  let μs (n : ℕ) : ProbabilityMeasure Field := ⟨boxGibbs g lam (σ n), hprob (σ n)⟩
  let μ : ProbabilityMeasure Field := ⟨ν, hν⟩
  have ht : Tendsto μs atTop (𝓝 μ) := tendsto_probability_of_localMoments hlocal
  let f (φ : Field) := Real.exp (∑ x ∈ s, φ x ^ 2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := ν) (μs := fun n => boxGibbs g lam (σ n)) hc (fun _ => (Real.exp_pos _).le)
    (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG)
  have hsub : ∀ᶠ n in atTop, s ⊆ box n :=
    (s.eventually_all).2 fun x _ => eventually_mem_box x
  have hb := (hσ.eventually hsub).mono fun n hn => hbound (σ n) s hn
  exact hlim.trans_lt ((liminf_le_of_frequently_le' hb.frequently).trans_lt ENNReal.ofReal_lt_top)

/-- The box exhaustion has a weak and local-moment limit once its monomial means are monotone. -/
theorem box_limit_of_monotone_monomials (hm : GibbsMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) (hprob : ∀ n, IsProbabilityMeasure (boxGibbs g lam n))
    (hmono : ∀ (s : Finset Site) (p : s →₀ ℕ),
      Monotone (fun n => ∫ φ, (∏ i : s, φ i ^ p i) ∂boxGibbs g lam n)) :
    ∃ ν : FiniteMeasure Field, Tendsto (boxGibbsFinite g lam) atTop (𝓝 ν) ∧
      IsFreeState g lam ν := by
  obtain ⟨C, hfinite, _, hsubseq, _⟩ := hm g hg {(lam, 0)} isCompact_singleton
  have hzero (n : ℕ) : ExteriorBoundedBy (box n) 0 0 := by
    intro x _
    simp
  have hbound (n : ℕ) (s : Finset Site) (hs : s ⊆ box n) :
      ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂boxGibbs g lam n ≤
        ENNReal.ofReal (Real.exp (C * s.card)) := by
    have hu : (SiteData.uniform lam 0 : SiteData Site).IsIn {(lam, 0)} := by
      constructor
      · intro x
        exact Set.mem_singleton _
      · intro x k
        exact ⟨zero_le_one, le_rfl⟩
    simpa only [dataSpecification_uniform, boxGibbs, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero] using
      (hfinite (SiteData.uniform lam 0) hu (box n) s hs 0 0 (hzero n)).2
  have hex (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ (τ : ℕ → ℕ) (ν : Measure Field), StrictMono τ ∧ IsProbabilityMeasure ν ∧
        ConvergesLocallyWithMoments (fun n => boxGibbs g lam (σ (τ n))) ν ∧
        ∀ s : Finset Site, ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂ν < ⊤ := by
    obtain ⟨τ, ν, hτ, hν, hc⟩ := hsubseq lam 0 (fun _ => lam) (fun _ => 0) (fun _ => 0)
      (fun n => box (σ n)) (fun _ => 0) (fun x => hσ.eventually (eventually_mem_box x))
      (fun n => hzero (σ n))
      (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using tendsto_const_nhds)
      tendsto_const_nhds tendsto_const_nhds
    exact ⟨τ, ν, hτ, hν.1.1, hc,
      localMoments_limit_exp hprob hν.1.1 (hσ.comp hτ.tendsto_atTop) hc C hbound⟩
  obtain ⟨σ₀, ν, hσ₀, hν, hc, hνexp⟩ := hex id tendsto_id
  have hmeans (s : Finset Site) (p : s →₀ ℕ) :
      Tendsto (fun n => ∫ φ, (∏ i : s, φ i ^ p i) ∂boxGibbs g lam n) atTop
        (𝓝 (∫ φ, (∏ i : s, φ i ^ p i) ∂ν)) :=
    (tendsto_iff_tendsto_subseq_of_monotone (hmono s p) hσ₀.tendsto_atTop).2
      ((hc s _ (localPowers_test s p).1 (localPowers_test s p).2).2.2)
  have hsub (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ τ : ℕ → ℕ, ConvergesLocallyWithMoments (fun n => boxGibbs g lam (σ (τ n))) ν := by
    obtain ⟨τ, ν', hτ, hν', hc', hν'exp⟩ := hex σ hσ
    have he : ν = ν' := by
      let := hν
      let := hν'
      refine fieldLaw_eq_of_monomial hνexp hν'exp
        (fun s p => (hc s _ (localPowers_test s p).1 (localPowers_test s p).2).1)
        (fun s p => (hc' s _ (localPowers_test s p).1 (localPowers_test s p).2).1) ?_
      intro s p
      exact tendsto_nhds_unique ((hmeans s p).comp (hσ.comp hτ.tendsto_atTop))
        (hc' s _ (localPowers_test s p).1 (localPowers_test s p).2).2.2
    exact ⟨τ, he ▸ hc'⟩
  have hlocal : ConvergesLocallyWithMoments (boxGibbs g lam) ν := by
    intro s f hf hp
    refine ⟨(hc s f hf hp).1, ?_, ?_⟩
    · by_contra hn
      obtain ⟨σ, hσ, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
      obtain ⟨τ, hτ⟩ := hsub σ hσ
      obtain ⟨n, hn⟩ := (hτ s f hf hp).2.1.exists
      exact hbad (τ n) hn
    · exact tendsto_of_subseq_tendsto fun σ hσ => by
        obtain ⟨τ, hτ⟩ := hsub σ hσ
        exact ⟨τ, (hτ s f hf hp).2.2⟩
  let μs (n : ℕ) : ProbabilityMeasure Field := ⟨boxGibbs g lam n, hprob n⟩
  let μ : ProbabilityMeasure Field := ⟨ν, hν⟩
  have hw : Tendsto μs atTop (𝓝 μ) := tendsto_probability_of_localMoments hlocal
  exact ⟨μ.toFiniteMeasure, (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ).comp hw,
    hν, hlocal⟩

end Phi44.Proofs
