module

public import YMFlow.Lib.Critical.RAC1

/-!
# YMFlow.Lib.Critical.RAC2

Library subject `Critical`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.LineId`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.LineId`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ}

/-! ## The periodic lift of a field of linear growth -/

theorem LG_of_le {A : Field ℤ (Lie N)} {D : ℝ} (hD : 0 ≤ D) (h : ∀ e, ‖A e‖ ≤ D * (1 + (pdist e.1 0 : ℝ))) :
    LG fun ℓ => YMFlow.Lib.Critical.crd A ℓ := by
  refine ⟨D, hD, fun ℓ => le_trans ?_ (h ℓ.1)⟩
  have h1 := abs_real_inner_le_norm (lieBasis N ℓ.2) (A ℓ.1)
  rwa [(lieBasis N).orthonormal.1, one_mul] at h1

theorem LG_A1 {X : Lie N} (hX : ‖X‖ = 1) : LG fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ :=
  LG_of_le zero_le_one fun e => (YMFlow.Lib.Taylor.norm_magA1_le X hX.le e).trans (by linarith)

theorem LG_aT {b : ℕ} (hb : 0 < b) {X : Lie N} (hX : ‖X‖ = 1) : LG fun ℓ => YMFlow.Lib.Critical.crd (YMFlow.Lib.Taylor.aT b X) ℓ :=
  LG_of_le (D := 3) (by norm_num) fun e => (YMFlow.Lib.Taylor.norm_aT_le b hb X hX e).trans (by linarith)

/-- The periodic lift of a field. -/
def pLift (A : Field ℤ (Lie N)) (L : ℕ+) : Field (Torus L) (Lie N) := fun e => A (YMFlow.Lib.Torus.lft e.1, e.2)

theorem pLift_line {L : ℕ → ℕ+} (hL : Tendsto (fun m => (L m : ℕ)) atTop atTop) {A : Field ℤ (Lie N)}
    (hA : LG fun ℓ => YMFlow.Lib.Critical.crd A ℓ) {θ : ℝ} (hθ : 0 < θ) : YMFlow.Lib.Critical.CLine hL θ (fun m => pLift A (L m)) fun ℓ => YMFlow.Lib.Critical.crd A ℓ := by
  have e : ∀ m ℓ, YMFlow.Lib.Critical.crd (pLift A (L m)) ℓ = YMFlow.Lib.Critical.crd A ((YMFlow.Lib.Critical.fSys N hL).lf m ℓ) := fun m ℓ => rfl
  refine ⟨?_, fun ℓ => ?_⟩
  · obtain ⟨D, hD, h⟩ := hA
    refine ⟨D * (1 + θ⁻¹), by positivity, Eventually.of_forall fun m ℓ => ?_⟩
    rw [e]
    refine (h _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have h1 : ((pdist ((YMFlow.Lib.Critical.fSys N hL).lf m ℓ).1.1 0 : ℕ) : ℝ) = (YMFlow.Lib.Critical.fSys N hL).nT m ℓ := (YMFlow.Lib.Critical.fSys N hL).nT_lf m ℓ
    rw [h1]
    have h2 := (YMFlow.Lib.Critical.fSys N hL).nT_nonneg m ℓ
    have h3 := Real.add_one_le_exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ)
    have h4 : 1 ≤ Real.exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ) := Real.one_le_exp (by positivity)
    have h5 : (YMFlow.Lib.Critical.fSys N hL).nT m ℓ = θ⁻¹ * (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ) := by field_simp
    have h6 : θ⁻¹ * (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ) ≤ θ⁻¹ * Real.exp (θ * (YMFlow.Lib.Critical.fSys N hL).nT m ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [add_mul, one_mul]
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(YMFlow.Lib.Critical.fSys N hL).lf_ev ℓ] with m hm
    rw [e, hm]

/-! ## The critical field at `A^{(1)}` -/

variable {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- The critical field on `ℤ⁴` has localised derivatives. -/
theorem uZ_jb (hr' : 0 < r') (hf : M2.IsCritFamZ K W0 r r' UZ CZ LZ) (h0 : ∀ n, 0 < c₁ n)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (ℓ : FLab N) : JB (YMFlow.Lib.Critical.uZ UZ ℓ) (M2.cellZ K.b ℓ.1.1) := by
  have h1 : ∀ f : Link ℤ, absSU ((1 : Field ℤ (SU N)) f) < r' := fun f => by
    rw [Pi.one_apply, YMFlow.Lib.Critical.absSU_one (YMFlow.Lib.Critical.hN1 K)]; exact hr'
  have hB := fun n => (hb n UZ CZ LZ hf 1 h1).1 ℓ.1 ℓ.2
  simp only [YMFlow.Lib.Critical.chart_one] at hB
  set a : ℝ := min (c₁ 0) (min (c₁ 1) (c₁ 2)) / 2
  have ha : 0 < a := by have := lt_min (h0 0) (lt_min (h0 1) (h0 2)); positivity
  have hac : ∀ n ≤ 2, 2 * a ≤ c₁ n := fun n hn => by
    have e1 : 2 * a = min (c₁ 0) (min (c₁ 1) (c₁ 2)) := by simp only [a]; ring
    rw [e1]
    interval_cases n
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(hB 2).1, YMFlow.Lib.Critical.C3 C₁, a, YMFlow.Lib.Critical.C3_nonneg C₁, ha, fun n hn f => ?_⟩
  have h2 := (hB n).2 (fun r => (f r).1) fun r => lieBasis N (f r).2
  have hp : ∏ i, ‖lieBasis N (f i).2‖ = 1 := Finset.prod_eq_one fun i _ => (lieBasis N).orthonormal.1 _
  rw [hp, mul_one] at h2
  refine le_trans h2 ((mul_le_mul (YMFlow.Lib.Critical.le_C3 C₁ hn) (YMFlow.Lib.Critical.exp_ptDiam_one ha.le (hac n hn) _ hn _) (Real.exp_pos _).le
    (YMFlow.Lib.Critical.C3_nonneg C₁)).trans (le_of_eq ?_))
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- **The limit of the critical fields is `sÃ^{(1)}`.** -/
theorem ulim_A1 (hr' : 0 < r') (hf : M2.IsCritFamZ K W0 r r' UZ CZ LZ) (h0 : ∀ n, 0 < c₁ n)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (h3 : M2.CriticalField.PartIII K W0 r r') {X : Lie N}
    (hX : ‖X‖ = 1) : YMFlow.Lib.Critical.ulim UZ (fun ℓ => YMFlow.Lib.Critical.crd (magA1 X) ℓ) = YMFlow.Lib.Critical.uA (YMFlow.Lib.Taylor.aT K.b X) := by
  obtain ⟨t₀, -, h3⟩ := h3
  have h4 := ((h3 X hX).2 UZ CZ LZ hf).1
  funext n ℓ
  by_cases hn : n ≤ 2
  · refine ((tIns_eq (uZ_jb hr' hf h0 hb ℓ) (magA1 X) (LG_A1 hX) hn).symm.trans ?_)
    have h5 := h4 ℓ.1 ℓ.2 n
    rw [YMFlow.Lib.Critical.chart_one] at h5
    refine h5.trans ?_
    unfold YMFlow.Lib.Critical.uA YMFlow.Lib.Critical.lnJ YMFlow.Lib.Critical.crd
    rw [YMFlow.Lib.Taylor.magTildeA1_eq]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    show (0 : ℝ) = if k + 3 = 1 then YMFlow.Lib.Critical.crd (YMFlow.Lib.Taylor.aT K.b X) ℓ else 0
    rw [if_neg (by omega)]

/-! ## `𝒢^𝒯` at `A^{(1)}` -/

theorem Dec.mono_a {L : ℕ → ℕ+} {I I' : Type} {J J' : ℕ → Type} {S : YMFlow.Lib.Critical.Sys L I J} {S' : YMFlow.Lib.Critical.Sys L I' J'} {a a' θ M : ℝ}
    {t : ∀ m, ℕ → J m → J' m → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (ha : a' ≤ a) : YMFlow.Lib.Critical.Dec S S' a' θ M t := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, h.mono fun m hm n hn i j => (hm n hn i j).trans (mul_le_mul_of_nonneg_left ?_ hD)⟩
  unfold YMFlow.Lib.Critical.wE
  have := mul_le_mul_of_nonneg_right ha (YMFlow.Lib.Critical.dT_nonneg S S' m i j)
  exact Real.exp_le_exp.2 (by linarith)

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) {θ a : ℝ}
include h

/-- In the limit, `𝒞⁻¹𝒞 = 1`. -/
theorem CSeq.hess_inv (H : HaarChart N) {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ} (hA : YMFlow.Lib.Critical.CLine h.hL θ A u)
    {cg : ℝ} (hr : Rates K cg c₁ a θ) (hcW : 1000 * θ ≤ c) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH) {n : ℕ} (hn : n ≤ 2)
    (i k : FLab N) : YMFlow.Lib.Critical.cv (YMFlow.Lib.Critical.hZJ K W0 (YMFlow.Lib.Critical.lnJ u) (YMFlow.Lib.Critical.ulim UZ u)) (YMFlow.Lib.Critical.tZJ K CZ u) n i k = YMFlow.Lib.Critical.oneF (inTree K.b) n i k := by
  have hθ := hr.θ0
  have hv := h.phi_vertex H hA hθ (hr.le (by norm_num)) hr.ac₁' (d := 2) (by norm_num) (μ := 8 * θ) (κ := c / 8) le_rfl
    (by linarith) (by push_cast; linarith)
  have hJ := h.hJ_both H hA hθ (hr.le (by norm_num)) hr.ac₁' (κ := c / 8) (by linarith) (by linarith)
    (a' := min a (c / 32)) ((min_le_right _ _).trans (by linarith))
  have hT := h.CJ_both hA hθ (hr.le (by norm_num)) hr.ac₁
  have h1 := Cvg.cv hJ.1 (hT.1.mono_a (min_le_left a (c / 32))) hJ.2 hT.2 hθ (by norm_num) (by norm_num)
    (le_min (hr.le (by norm_num)) (by linarith)) n hn i k
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.hJ_tF hv.smooth hcH hpos, (YMFlow.Lib.Critical.fSys N h.hLf).lf_ev i, (YMFlow.Lib.Critical.fSys N h.hLf).lf_ev k] with m hm h2 h3
  rw [hm n hn]
  unfold YMFlow.Lib.Critical.oneF
  have e1 : ((YMFlow.Lib.Critical.fSys N h.hLf).pr m i = (YMFlow.Lib.Critical.fSys N h.hLf).pr m k) ↔ i = k :=
    ⟨fun x => by rw [← h2, x, h3], fun x => by rw [x]⟩
  have e2 : inTreeT K.b ((YMFlow.Lib.Critical.fSys N h.hLf).pr m i).1 ↔ inTree K.b i.1 :=
    YMFlow.Lib.Graphs.inTreeT_projLink_iff (b := K.b) (Dvd.intro _ rfl) i.1
  have e3 : (n = 0 ∧ i = k ∧ ¬ inTree K.b i.1) ↔ (n = 0 ∧ (YMFlow.Lib.Critical.fSys N h.hLf).pr m i = (YMFlow.Lib.Critical.fSys N h.hLf).pr m k ∧
      ¬ inTreeT K.b ((YMFlow.Lib.Critical.fSys N h.hLf).pr m i).1) := and_congr Iff.rfl (and_congr e1.symm (not_congr e2.symm))
  by_cases hx : n = 0 ∧ i = k ∧ ¬ inTree K.b i.1
  · rw [if_pos hx, if_pos (e3.1 hx)]
  · rw [if_neg hx, if_neg fun y => hx (e3.2 y)]

end YMFlow.Lib.Critical

end
