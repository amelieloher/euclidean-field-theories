module

public import YMFlow.M3.Proofs.Graphs.NPi

/-!
# x.graphs, stage 6o: the vertices of `-log|det(𝔨𝒟(A))|` with one and two slots, as finite sums

The derivatives of `𝒟` are supported at one link and its ends, so the traces of `logDetDerivZ` are finite sums: `ld_one` for one slot and
`ld_two` for two slots (the two surjections of two slots onto two factors give the same trace).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (ww)
open scoped Classical Topology

variable {N : ℕ}

/-! ## Supports -/

theorem dd_off_link (U : Field ℤ (YMFlow.SU N)) {d : ℕ} (js : Fin d → FLab N) {i : FLab N} (φ : GLab N) {r : Fin d} (h : (js r).1 ≠ i.1) :
    gaugeDDerivZ U js i φ = 0 := by
  rw [gaugeDDerivZ_eq]
  refine loc_off (K := {i.1}) (F := fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N i.2) (ww (zU U i.1 φ) (A i.1)))
    (fun A A' hA => by rw [hA i.1 (Finset.mem_singleton_self _)]) (fun n => ?_) (fun r => (js r).1) (fun r => lieBasis N (js r).2) (i := r)
    (by simpa using h)
  exact link_loc (f := fun Y => inner ℝ (lieBasis N i.2) (ww (zU U i.1 φ) Y)) (fun n => contDiffAt_const.inner ℝ (YMFlow.Lib.Taylor.contDiffAt_ww _ n)) i.1 n

theorem dd_off_pt (U : Field ℤ (YMFlow.SU N)) {d : ℕ} (js : Fin d → FLab N) {i : FLab N} {φ : GLab N} (h : φ ∉ eP i) :
    gaugeDDerivZ U js i φ = 0 := by
  have e : zU U i.1 φ = ∑ b ∈ (∅ : Finset (Fin 0)), (0 : ℝ) • (0 : Lie N × Lie N) := by
    have h1 : i.1.1 ≠ φ.1 := fun q => h (Finset.mem_product.2 ⟨Finset.mem_insert.2 (.inl q.symm), Finset.mem_univ _⟩)
    have h2 : i.1.tgt ≠ φ.1 := fun q => h (Finset.mem_product.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton.2 q.symm), Finset.mem_univ _⟩)
    rw [Finset.sum_empty]
    refine Prod.ext (Pi.single_eq_of_ne h1 _) ?_
    show adSU (U i.1) ((Pi.single φ.1 (lieBasis N φ.2) : Pt ℤ → Lie N) i.1.tgt) = 0
    rw [Pi.single_eq_of_ne h2, YMFlow.Lib.SUChart.adSU_zero]
  rw [gaugeDDerivZ_eq, e, dW_sum, Finset.sum_empty]

theorem dd_cast (U : Field ℤ (YMFlow.SU N)) {c d : ℕ} (h : c = d) {js : Fin c → FLab N} {js' : Fin d → FLab N} (hj : ∀ r, js r = js' (Fin.cast h r))
    (i : FLab N) (φ : GLab N) : gaugeDDerivZ U js i φ = gaugeDDerivZ U js' i φ := by
  subst h
  rw [show js = js' from funext hj]

/-! ## The factors -/

theorem mono_cast {c d : ℕ} (h : c = d) {f : Fin c → Fin d} (hf : StrictMono f) (r : Fin c) : f r = Fin.cast h r := by
  subst h
  have h1 : Set.range f = Set.range (id : Fin c → Fin c) := by
    rw [Set.range_id]; exact (Finite.surjective_of_injective hf.injective).range_eq
  exact congrFun ((StrictMono.range_inj hf strictMono_id).1 h1) r

theorem fiber_one {d : ℕ} (σ : Fin d → Fin 1) : ∃ h : (Finset.univ.filter fun r => σ r = 0).card = d, ∀ r, fiberEnum σ 0 r = Fin.cast h r := by
  have h : (Finset.univ.filter fun r => σ r = 0).card = d := by
    rw [Finset.filter_true_of_mem fun r _ => Subsingleton.elim _ _, Finset.card_univ, Fintype.card_fin]
  refine ⟨h, fun r => ?_⟩
  exact mono_cast h (Finset.orderEmbOfFin _ rfl).strictMono r

theorem fiber_single {σ : Fin 2 → Fin 2} {k k' : Fin 2} (h : ∀ r, σ r = k ↔ r = k') :
    ∃ _ : (Finset.univ.filter fun r => σ r = k).card = 1, ∀ r, fiberEnum σ k r = k' := by
  have h1 : (Finset.univ.filter fun r => σ r = k) = {k'} := by
    ext r; rw [Finset.mem_filter, Finset.mem_singleton, ← h]; simp
  refine ⟨by rw [h1, Finset.card_singleton], fun r => ?_⟩
  have h2 := Finset.orderEmbOfFin_mem (Finset.univ.filter fun r => σ r = k) rfl r
  exact (h _).1 (Finset.mem_filter.1 h2).2

variable (b : ℕ) (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (U : Field ℤ (YMFlow.SU N))

/-- A factor of the traces: `Σ_a 𝒩(φ,(e,a)) 𝒟_js((e,a),φ')`. -/
def Fa {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (φ φ' : GLab N) : ℝ :=
  ∑ a, gaugeNZ (tgo N b) (gk inv) b U φ (e, a) * gaugeDDerivZ U js (e, a) φ'

theorem fa_tsum {d : ℕ} (js : Fin d → FLab N) (r : Fin d) (φ φ' : GLab N) :
    ∑' i : FLab N, gaugeNZ (tgo N b) (gk inv) b U φ i * gaugeDDerivZ U js i φ' = Fa b inv U js (js r).1 φ φ' := by
  rw [tsum_eq_sum (s := {(js r).1} ×ˢ Finset.univ) fun i hi => by
    rw [dd_off_link U js φ' (r := r) fun q => hi (Finset.mem_product.2 ⟨Finset.mem_singleton.2 q.symm, Finset.mem_univ _⟩), mul_zero],
    Finset.sum_product, Finset.sum_singleton]
  rfl

theorem fa_off {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) (φ : GLab N) {φ' : GLab N} (h : φ' ∉ ({e.1, e.tgt} : Finset (Pt ℤ)) ×ˢ Finset.univ) :
    Fa b inv U js e φ φ' = 0 :=
  Finset.sum_eq_zero fun a _ => by rw [dd_off_pt U js (i := (e, a)) h, mul_zero]

/-- The trace with one factor. -/
def Tr1 {d : ℕ} (js : Fin d → FLab N) (e : Link ℤ) : ℝ :=
  ∑ φ ∈ ({e.1, e.tgt} : Finset (Pt ℤ)) ×ˢ (Finset.univ : Finset (LieIdx N)), if InCoarseZ b φ.1 then 0 else Fa b inv U js e φ φ

/-- The trace with two factors. -/
def Tr2 (p q : FLab N) : ℝ :=
  ∑ φ ∈ ({q.1.1, q.1.tgt} : Finset (Pt ℤ)) ×ˢ (Finset.univ : Finset (LieIdx N)),
    ∑ ψ ∈ ({p.1.1, p.1.tgt} : Finset (Pt ℤ)) ×ˢ (Finset.univ : Finset (LieIdx N)),
      if InCoarseZ b φ.1 ∨ InCoarseZ b ψ.1 then 0 else Fa b inv U ![p] p.1 φ ψ * Fa b inv U ![q] q.1 ψ φ

theorem tr2_symm (p q : FLab N) : Tr2 b inv U p q = Tr2 b inv U q p := by
  unfold Tr2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => ?_
  rw [mul_comm (Fa b inv U ![p] p.1 ψ φ)]
  simp only [or_comm (a := InCoarseZ b ψ.1)]

theorem tr1_eq {d : ℕ} (is : Fin d → FLab N) (r : Fin d) (σ : Fin d → Fin 1) :
    ∑' φs : Fin 1 → GLab N, logDetTerm (tgo N b) (gk inv) b U is σ φs = Tr1 b inv U is (is r).1 := by
  obtain ⟨hc, hf⟩ := fiber_one σ
  have h1 : ∀ φs : Fin 1 → GLab N, logDetTerm (tgo N b) (gk inv) b U is σ φs =
      if InCoarseZ b (φs 0).1 then 0 else Fa b inv U is (is r).1 (φs 0) (φs 0) := fun φs => by
    unfold logDetTerm
    by_cases h : InCoarseZ b (φs 0).1
    · rw [if_pos h, if_neg fun q => q 0 h]
    · rw [if_neg h, if_pos fun k => by rw [Subsingleton.elim k 0]; exact h, Fin.prod_univ_one, ← fa_tsum b inv U is r]
      unfold logDetFactor
      refine tsum_congr fun i => congrArg₂ _ rfl ?_
      rw [dd_cast U hc (js' := is) fun r => congrArg is (hf r)]
      rfl
  simp only [h1]
  rw [← (Equiv.funUnique (Fin 1) (GLab N)).symm.tsum_eq]
  exact tsum_eq_sum fun φ hφ => by
    show (if InCoarseZ b φ.1 then 0 else Fa b inv U is (is r).1 φ φ) = 0
    rw [fa_off b inv U is _ _ hφ, ite_self]

theorem tr2_eq (is : Fin 2 → FLab N) {σ : Fin 2 → Fin 2} {k0 k1 : Fin 2} (h0 : ∀ r, σ r = 0 ↔ r = k0) (h1 : ∀ r, σ r = 1 ↔ r = k1) :
    ∑' φs : Fin 2 → GLab N, logDetTerm (tgo N b) (gk inv) b U is σ φs = Tr2 b inv U (is k0) (is k1) := by
  obtain ⟨c0, f0⟩ := fiber_single h0
  obtain ⟨c1, f1⟩ := fiber_single h1
  have e1 : ∀ φ ψ : GLab N, logDetTerm (tgo N b) (gk inv) b U is σ ![φ, ψ] =
      if InCoarseZ b φ.1 ∨ InCoarseZ b ψ.1 then 0 else Fa b inv U ![is k0] (is k0).1 φ ψ * Fa b inv U ![is k1] (is k1).1 ψ φ := fun φ ψ => by
    unfold logDetTerm
    by_cases h : InCoarseZ b φ.1 ∨ InCoarseZ b ψ.1
    · rw [if_pos h, if_neg fun q => h.elim (q 0) (q 1)]
    · rw [not_or] at h
      rw [if_neg (not_or.2 h), if_pos (Fin.forall_fin_two.2 h), Fin.prod_univ_two]
      refine congrArg₂ _ ((tsum_congr fun i => congrArg₂ _ rfl ?_).trans (fa_tsum b inv U ![is k0] 0 φ ψ))
        ((tsum_congr fun i => congrArg₂ _ rfl ?_).trans (fa_tsum b inv U ![is k1] 0 ψ φ))
      · rw [dd_cast U c0 (js' := ![is k0]) fun r => by rw [f0, Subsingleton.elim (Fin.cast c0 r) 0]; rfl]
        rfl
      · rw [dd_cast U c1 (js' := ![is k1]) fun r => by rw [f1, Subsingleton.elim (Fin.cast c1 r) 0]; rfl]
        rfl
  rw [← (finTwoArrowEquiv (GLab N)).symm.tsum_eq]
  have e2 : ∀ p : GLab N × GLab N, logDetTerm (tgo N b) (gk inv) b U is σ ((finTwoArrowEquiv (GLab N)).symm p) =
      if InCoarseZ b p.1.1 ∨ InCoarseZ b p.2.1 then 0 else Fa b inv U ![is k0] (is k0).1 p.1 p.2 * Fa b inv U ![is k1] (is k1).1 p.2 p.1 :=
    fun p => e1 p.1 p.2
  simp only [e2]
  unfold Tr2
  rw [← Finset.sum_product']
  refine tsum_eq_sum fun p hp => ?_
  by_cases h3 : p.1 ∈ ({(is k1).1.1, (is k1).1.tgt} : Finset (Pt ℤ)) ×ˢ (Finset.univ : Finset (LieIdx N))
  · have h4 := fun q => hp (Finset.mem_product.2 ⟨h3, q⟩)
    rw [fa_off b inv U _ _ _ h4, zero_mul, ite_self]
  · rw [fa_off b inv U _ _ p.2 h3, mul_zero, ite_self]

theorem sum_sg {d : ℕ} (r : Fin d) {f : (Fin d → Fin 1) → ℝ} {v : ℝ} (h : ∀ σ, f σ = v) :
    ∑ σ : Fin d → Fin 1, (if Function.Surjective σ then f σ else 0) = v := by
  rw [Fintype.sum_unique, if_pos (show Function.Surjective _ from fun k => ⟨r, Subsingleton.elim _ _⟩), h]

/-- **The vertex with one slot.** -/
theorem ld_one (is : Fin 1 → FLab N) : logDetDerivZ (tgo N b) (gk inv) b U is = -Tr1 b inv U is (is 0).1 := by
  unfold logDetDerivZ
  refine (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) (if_pos rfl) (if_neg (by decide))).trans ?_)
  refine (zero_add _).trans ((congrArg _ (sum_sg 0 (tr1_eq b inv U is 0))).trans ?_)
  simp

/-- **The vertex with two slots.** -/
theorem ld_two (is : Fin 2 → FLab N) : logDetDerivZ (tgo N b) (gk inv) b U is = -Tr1 b inv U is (is 0).1 + Tr2 b inv U (is 0) (is 1) := by
  have hs : ∀ f : (Fin 2 → Fin 2) → ℝ, ∑ σ : Fin 2 → Fin 2, (if Function.Surjective σ then f σ else 0) = f ![0, 1] + f ![1, 0] := fun f => by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have a0 : ¬ Function.Surjective (![0, 0] : Fin 2 → Fin 2) := by decide
    have a1 : Function.Surjective (![0, 1] : Fin 2 → Fin 2) := by decide
    have a2 : Function.Surjective (![1, 0] : Fin 2 → Fin 2) := by decide
    have a3 : ¬ Function.Surjective (![1, 1] : Fin 2 → Fin 2) := by decide
    simp only [finTwoArrowEquiv_symm_apply, if_neg a0, if_pos a1, if_pos a2, if_neg a3, zero_add, add_zero]
  unfold logDetDerivZ
  refine (Fin.sum_univ_three _).trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_pos rfl) (if_neg (by decide))) (if_neg (by decide))).trans ?_)
  refine congrArg₂ _ ((zero_add _).trans ?_) ?_
  · refine (congrArg _ (sum_sg 0 (tr1_eq b inv U is 0))).trans ?_
    simp
  · refine (congrArg _ (hs fun σ => ∑' φs : Fin 2 → GLab N, logDetTerm (tgo N b) (gk inv) b U is σ φs)).trans ?_
    rw [tr2_eq b inv U is (k0 := 0) (k1 := 1) (by decide) (by decide), tr2_eq b inv U is (k0 := 1) (k1 := 0) (by decide) (by decide),
      tr2_symm b inv U (is 1)]
    norm_num
    ring

end YMFlow.M3.Proofs.Graphs
