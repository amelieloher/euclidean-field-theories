module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.PK3
public import YMFlow.Lib.Ward.Ward11
public import YMFlow.Lib.Taylor.Taylor03

/-!
# YMFlow.Lib.Ward.RM1

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.FRa`
- `YMFlow.M3.Proofs.Ward.JG`
- `YMFlow.M3.Proofs.Ward.JS`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward.FRA

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {Ix P : Type} [DecidableEq Ix]
variable {X : Lie N} {dF : SiteData Ix} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {K : P → Finset Ix} {T : P → ℝ → (Ix → Lie N) → ℝ} {τ : ℝ} {sh : Pt ℤ → P → P}
variable (h : FRA X dF supp v K T τ sh)
include h

/-- The sum over the finitely many terms which contain the first label. -/
theorem eq_sum (i : Ix × LieIdx N) (l : List (Ix × LieIdx N)) {t : ℝ} (ht : |t| < τ) : PhF T τ (i :: l) t =
    ∑ p ∈ (h.fin i.1).toFinset, YMFlow.Lib.Taylor.dD (T p t) 0 ((i :: l).map dL) := by
  unfold PhF
  rw [if_pos ht]
  refine tsum_eq_sum fun p hp => h.dD_off p ht _ (a := dL i) (by simp) fun q => hp ((h.fin i.1).mem_toFinset.2 q)

theorem cd (i : Ix × LieIdx N) (l : List (Ix × LieIdx N)) : ContDiffAt ℝ 2 (PhF T τ (i :: l)) 0 := by
  have h0 : |(0 : ℝ)| < τ := by rw [abs_zero]; exact h.pos
  have e : PhF T τ (i :: l) =ᶠ[𝓝 0] fun t => ∑ p ∈ (h.fin i.1).toFinset, iteratedFDeriv ℝ ((i :: l).map dL).length
      (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) 0 fun j => rsK (K p) (YMFlow.Lib.Taylor.fieldsL ((i :: l).map dL) j) :=
    h.ev_lt.mono fun t ht => (h.eq_sum i l ht).trans (Finset.sum_congr rfl fun p _ => h.dD_eq' p ht _)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  exact ContDiffAt.sum fun p _ => contDiffAt_iter_partial
    (G := fun q : ℝ × (K p → Lie N) => T p q.1 (YMFlow.Lib.Taylor.extK (K p) q.2)) (fun n => h.sm p 0 h0 n) _ 2 _

/-- The points where the term is `C¹`. -/
theorem smooth_nhd (p : P) {t : ℝ} (ht : |t| < τ) :
    YMFlow.Lib.Taylor.SliceNhd {A : Ix → Lie N | ContDiffAt ℝ 1 (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) (rsK (K p) A)} 0 := by
  intro m F
  have hc : Continuous fun y : Fin m → ℝ => YMFlow.Lib.Misc.sliceL (fun i => rsK (K p) (F i)) y := ContinuousLinearMap.continuous _
  have h1 : ∀ᶠ a in 𝓝 (0 : K p → Lie N), ContDiffAt ℝ 1 (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) a :=
    (h.sm1 p ht 1).eventually (by simp)
  have h2 := hc.tendsto 0
  rw [map_zero] at h2
  filter_upwards [h2.eventually h1] with y hy
  have e : rsK (K p) ((0 : Ix → Lie N) + ∑ i, y i • F i) = YMFlow.Lib.Misc.sliceL (fun i => rsK (K p) (F i)) y := by
    funext k; simp [rsK, YMFlow.Lib.Misc.sliceL_apply]
  show ContDiffAt ℝ 1 _ (rsK (K p) _)
  rw [e]; exact hy

theorem orbit (p : P) {t : ℝ} (ht : |t| < τ) (φ : GLab N) (l : List (Ix × Lie N))
    (hG : ∀ k ∈ supp φ.1, ∀ γ, YMFlow.Lib.Taylor.SmL l.length (fun A : Ix → Lie N => inner ℝ (lieBasis N γ) (v k φ t (A k))) 0 l) :
    ∑ k ∈ supp φ.1, ∑ γ : LieIdx N, ((YMFlow.Lib.Graphs.split l).map fun pq => YMFlow.Lib.Taylor.dD (T p t) 0 (pq.1 ++ [(k, lieBasis N γ)]) *
      YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N γ) (v k φ t (A k))) 0 pq.2).sum = 0 := by
  obtain ⟨S, hS, hcurve⟩ := h.inv p t ht φ
  refine YMFlow.Lib.Taylor.orbit_dD_eq_zero (T p t) 0 (supp φ.1) (fun k γ A => inner ℝ (lieBasis N γ) (v k φ t (A k)))
    (hS.inter (h.smooth_nhd p ht)) ?_ l (fun _ _ _ => h.smL p ht _ _) hG
  rintro A ⟨hA, hAs⟩
  obtain ⟨cv, hc0, hcd, hinv⟩ := hcurve A hA
  refine YMFlow.Lib.Taylor.orbit_sum_eq_zero (T p t) A (supp φ.1) ?_ cv (fun k => v k φ t (A k)) hc0 hcd hinv
  have e : (fun b : supp φ.1 → Lie N => T p t (A + YMFlow.Lib.Taylor.extK (supp φ.1) b)) = fun b =>
      T p t (YMFlow.Lib.Taylor.extK (K p) (rsK (K p) A + rsK (K p) (YMFlow.Lib.Taylor.extKL (supp φ.1) b))) := by
    funext b
    rw [h.eq_rs]
    rfl
  rw [e]
  have h1 : ContDiffAt ℝ 1 (fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) (rsK (K p) A + rsK (K p) (YMFlow.Lib.Taylor.extKL (supp φ.1) 0)) := by
    rw [map_zero]
    have : rsK (K p) (0 : Ix → Lie N) = 0 := rfl
    rw [this, add_zero]; exact hAs
  have h2 : ContDiffAt ℝ 1 (fun b : supp φ.1 → Lie N => rsK (K p) A + rsK (K p) (YMFlow.Lib.Taylor.extKL (supp φ.1) b)) 0 := by
    refine contDiffAt_const.add ?_
    rw [contDiffAt_pi]
    intro k
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ix => Lie N) k.1).comp (YMFlow.Lib.Taylor.extKL (supp φ.1))).contDiff.contDiffAt
  exact ContDiffAt.comp (g := fun a : K p → Lie N => T p t (YMFlow.Lib.Taylor.extK (K p) a)) (0 : supp φ.1 → Lie N) h1 h2

/-- **`ActOk` for an action of finite range.** -/
theorem actOk {d : Ix → ℝ → Lie N → ℝ} (g : GaugeV supp v d) : ActOk supp v (PhF T τ) where
  cd := h.cd
  perm {l l'} hp t := by
    unfold PhF
    split_ifs with ht
    · exact tsum_congr fun p => YMFlow.Lib.Taylor.dD_perm _ (hp.map dL) 0 (h.smL p ht _ _)
    · rfl
  st k := h.ev_lt.mono fun t ht => by
    unfold PhF
    rw [if_pos ht]
    exact (tsum_congr fun p => h.st p t k ht).trans tsum_zero
  hs l φ t := by
    by_cases ht : |t| < τ
    · have hG : ∀ k ∈ supp φ.1, ∀ γ, YMFlow.Lib.Taylor.SmL (l.map dL).length (fun A : Ix → Lie N => inner ℝ (lieBasis N γ) (v k φ t (A k))) 0
          (l.map dL) := fun k _ γ => SmL_link (g.cd k φ t γ _) k _
      have s1 : ∀ (k : Ix × LieIdx N) (pq : List (Ix × LieIdx N) × List (Ix × LieIdx N)),
          Summable fun p => YMFlow.Lib.Taylor.dD (T p t) 0 ((pq.1 ++ [k]).map dL) * vDl v pq.2 k φ t := fun k pq => by
        refine Summable.mul_right _ (summable_of_hasFiniteSupport ?_)
        refine (h.fin k.1).subset fun p hp => ?_
        by_contra q
        exact hp (h.dD_off p ht _ (a := dL k) (by simp) q)
      have s2 := fun k : Ix × LieIdx N => list_sum_tsum (YMFlow.Lib.Graphs.split l)
        (fun pq p => YMFlow.Lib.Taylor.dD (T p t) 0 ((pq.1 ++ [k]).map dL) * vDl v pq.2 k φ t) fun pq _ => s1 k pq
      have s3 : ∀ k : Ix × LieIdx N, ((YMFlow.Lib.Graphs.split l).map fun pq => PhF T τ (pq.1 ++ [k]) t * vDl v pq.2 k φ t).sum =
          ∑' p, ((YMFlow.Lib.Graphs.split l).map fun pq => YMFlow.Lib.Taylor.dD (T p t) 0 ((pq.1 ++ [k]).map dL) * vDl v pq.2 k φ t).sum := fun k => by
        rw [← (s2 k).1]
        refine congrArg List.sum (List.map_congr_left fun pq _ => ?_)
        unfold PhF
        rw [if_pos ht]
        exact (tsum_mul_right).symm
      rw [Finset.sum_congr rfl fun k _ => s3 k, ← Summable.tsum_finsetSum fun k _ => (s2 k).2]
      refine (tsum_congr fun p => ?_).trans tsum_zero
      rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => ?_).trans (h.orbit p ht φ (l.map dL) hG)
      rw [split_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun pq _ => ?_)
      simp only [Function.comp, vDl, List.map_append, List.map_cons, List.map_nil]
    · refine Finset.sum_eq_zero fun k _ => ?_
      have : ∀ l, PhF T τ l t = 0 := fun l => if_neg ht
      simp only [this, zero_mul]
      simp

end YMFlow.Lib.Ward.FRA

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem dvZ_inj {b : ℕ} {x y : Pt ℤ} (hx : CoP b x) (hy : CoP b y) (h : YMFlow.Lib.Misc.cellOf b x = YMFlow.Lib.Misc.cellOf b y) : x = y := by
  rw [← hx, ← hy, h]


/-- The Haar densities of the joint space. -/
def hJ (H : HaarChart N) (b : ℕ) (X : Lie N) : JLink → ℝ → Lie N → ℝ
  | .inl k => hL H (fineX b X) k
  | .inr k => hL H X k

theorem sC_dv {b : ℕ} {φ ψ : GLab N} (hφ : CoP b φ.1) (hψ : CoP b ψ.1) (c : LieIdx N) :
    sC (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) c (YMFlow.Lib.Misc.cellOf b ψ.1, ψ.2) = sC φ c ψ := by
  unfold sC
  by_cases e : φ.1 = ψ.1
  · rw [if_pos e, if_pos (congrArg _ e)]
  · rw [if_neg e, if_neg fun q => e (dvZ_inj hφ hψ q)]

theorem gaugeV_joint (H : HaarChart N) (b : ℕ) (X : Lie N) : GaugeV (sJ b) (vJ b X) (hJ H b X) where
  off k φ t hk := by
    cases k with
    | inl k => exact (gaugeV_one H (fineX b X)).off k φ t fun q => hk (Finset.inl_mem_disjSum.2 q)
    | inr k =>
      show (if CoP b φ.1 then _ else _) = _
      split_ifs with h
      · refine (gaugeV_one H X).off k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) t fun q => hk (Finset.inr_mem_disjSum.2 ?_)
        rw [if_pos h]; exact q
      · rfl
  sm k φ t n := by
    cases k with
    | inl k => exact (gaugeV_one H (fineX b X)).sm k φ t n
    | inr k =>
      show ContDiffAt ℝ n (if CoP b φ.1 then _ else _) 0
      split_ifs
      · exact (gaugeV_one H X).sm k _ t n
      · exact contDiffAt_const
  comm k φ ψ t := by
    cases k with
    | inl k => exact (gaugeV_one H (fineX b X)).comm k φ ψ t
    | inr k =>
      show ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (if CoP b ψ.1 then _ else _) Y ((if CoP b φ.1 then _ else _ : Lie N → Lie N) Y) -
        fderiv ℝ (if CoP b φ.1 then _ else _) Y ((if CoP b ψ.1 then _ else _ : Lie N → Lie N) Y) =
          ∑ c, sC φ c ψ • (if CoP b φ.1 then _ else _ : Lie N → Lie N) Y
      by_cases h : CoP b φ.1
      · by_cases h' : CoP b ψ.1
        · simp only [if_pos h, if_pos h']
          refine ((gaugeV_one H X).comm k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) (YMFlow.Lib.Misc.cellOf b ψ.1, ψ.2) t).mono fun Y hY => hY.trans ?_
          exact Finset.sum_congr rfl fun c _ => by rw [sC_dv h h']
        · have e : ∀ c, sC φ c ψ = 0 := fun c => if_neg fun q : φ.1 = ψ.1 => h' (q ▸ h)
          simp only [if_pos h, if_neg h', e, zero_smul, Finset.sum_const_zero, map_zero, sub_zero]
          exact Eventually.of_forall fun Y => by simp
      · simp only [if_neg h, smul_zero, Finset.sum_const_zero, map_zero, zero_sub]
        exact Eventually.of_forall fun Y => by simp
  hsm k t n := by cases k <;> exact (gaugeV_one H _).hsm _ t n
  hD k t := by cases k <;> exact (gaugeV_one H _).hD _ t
  hdiv k φ t := by
    cases k with
    | inl k => exact (gaugeV_one H (fineX b X)).hdiv k φ t
    | inr k =>
      show ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (hL H X k t) Y ((if CoP b φ.1 then _ else _ : Lie N → Lie N) Y) =
        ∑ β, inner ℝ (lieBasis N β) (fderiv ℝ (if CoP b φ.1 then _ else _) Y (lieBasis N β))
      split_ifs
      · exact (gaugeV_one H X).hdiv k _ t
      · exact Eventually.of_forall fun Y => by simp

theorem gaugeT_joint (H : HaarChart N) (b : ℕ) (X : Lie N) : GaugeT (vJ b X) (hJ H b X) where
  c0 k φ := by
    obtain ⟨k, γ⟩ := k
    cases k with
    | inl k => exact (gaugeT_one H (fineX b X)).c0 (k, γ) φ
    | inr k =>
      by_cases h : CoP b φ.1
      · have : vD0 (vJ b X) (.inr k, γ) φ = vD0 (vL X) (k, γ) (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) := by
          funext t; simp [vD0, vJ, h]
        rw [this]; exact (gaugeT_one H X).c0 _ _
      · have : vD0 (vJ b X) (.inr k, γ) φ = fun _ => 0 := by
          funext t; simp [vD0, vJ, h]
        rw [this]; exact contDiffAt_const
  c1 i k φ := by
    obtain ⟨k, γ⟩ := k
    obtain ⟨i, γ'⟩ := i
    cases k with
    | inl k =>
      cases i with
      | inl i =>
        have : vD1 (vJ b X) (.inl i, γ') (.inl k, γ) φ = vD1 (vL (fineX b X)) (i, γ') (k, γ) φ := by
          funext t; simp [vD1, vJ]
        rw [this]; exact (gaugeT_one H _).c1 _ _ _
      | inr i =>
        have : vD1 (vJ b X) (.inr i, γ') (.inl k, γ) φ = fun _ => 0 := by funext t; simp [vD1]
        rw [this]; exact contDiffAt_const
    | inr k =>
      cases i with
      | inl i =>
        have : vD1 (vJ b X) (.inl i, γ') (.inr k, γ) φ = fun _ => 0 := by funext t; simp [vD1]
        rw [this]; exact contDiffAt_const
      | inr i =>
        by_cases h : CoP b φ.1
        · have : vD1 (vJ b X) (.inr i, γ') (.inr k, γ) φ = vD1 (vL X) (i, γ') (k, γ) (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) := by
            funext t; simp [vD1, vJ, h]
          rw [this]; exact (gaugeT_one H X).c1 _ _ _
        · have : vD1 (vJ b X) (.inr i, γ') (.inr k, γ) φ = fun _ => 0 := by funext t; simp [vD1, vJ, h]
          rw [this]; exact contDiffAt_const
  c2 i j k φ := by
    obtain ⟨k, γ⟩ := k
    obtain ⟨i, γ'⟩ := i
    obtain ⟨j, γ''⟩ := j
    by_cases e : i = k ∧ j = k
    · obtain ⟨rfl, rfl⟩ := e
      cases j with
      | inl k =>
        have : vD2 (vJ b X) (.inl k, γ') (.inl k, γ'') (.inl k, γ) φ = vD2 (vL (fineX b X)) (k, γ') (k, γ'') (k, γ) φ := by
          funext t; simp [vD2, vJ]
        rw [this]; exact (gaugeT_one H _).c2 _ _ _ _
      | inr k =>
        by_cases h : CoP b φ.1
        · have : vD2 (vJ b X) (.inr k, γ') (.inr k, γ'') (.inr k, γ) φ =
              vD2 (vL X) (k, γ') (k, γ'') (k, γ) (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) := by
            funext t; simp [vD2, vJ, h]
          rw [this]; exact (gaugeT_one H X).c2 _ _ _ _
        · have : vD2 (vJ b X) (.inr k, γ') (.inr k, γ'') (.inr k, γ) φ = fun _ => 0 := by
            funext t
            have h0 : fderiv ℝ (fderiv ℝ (fun _ : Lie N => (0 : Lie N))) 0 = 0 := by simp
            simp [vD2, vJ, h]
          rw [this]; exact contDiffAt_const
    · have : vD2 (vJ b X) (i, γ') (j, γ'') (k, γ) φ = fun _ => 0 := funext fun t => if_neg e
      rw [this]; exact contDiffAt_const
  ch i j := by
    obtain ⟨i, γ⟩ := i
    obtain ⟨j, γ'⟩ := j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have : vH2 (hJ H b X) (.inl i, γ) (.inl j, γ') = vH2 (hL H (fineX b X)) (i, γ) (j, γ') := by
          funext t; simp [vH2, hJ]
        rw [this]; exact (gaugeT_one H _).ch _ _
      | inr j =>
        have : vH2 (hJ H b X) (.inl i, γ) (.inr j, γ') = fun _ => 0 := by funext t; simp [vH2]
        rw [this]; exact contDiffAt_const
    | inr i =>
      cases j with
      | inl j =>
        have : vH2 (hJ H b X) (.inr i, γ) (.inl j, γ') = fun _ => 0 := by funext t; simp [vH2]
        rw [this]; exact contDiffAt_const
      | inr j =>
        have : vH2 (hJ H b X) (.inr i, γ) (.inr j, γ') = vH2 (hL H X) (i, γ) (j, γ') := by
          funext t; simp [vH2, hJ]
        rw [this]; exact (gaugeT_one H _).ch _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε) (X : Lie N)


/-- The range of `t` from the result on the image of `U^{(t/b²)}`. -/
theorem cpTau_exists {t₀ : ℝ} (ht₀ : 0 < t₀) (him : ∀ t : ℝ, |t| ≤ t₀ → ∀ (y : Pt ℤ) (i : Dir),
    K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i)) : ∃ τ, CpTau K X τ := by
  have hd := K.δ₀_pos
  obtain ⟨η, hη, hs⟩ := YMFlow.Lib.SUChart.exists_absSU_expSU_lt (N := N) (YMFlow.Lib.Misc.K_N_pos K) (δ := K.δ₀ / 2) (by positivity)
  refine ⟨min t₀ (η / (‖fineX K.b X‖ + 1)), lt_min ht₀ (by positivity), fun t ht => (hs _ ?_).le, fun t ht f => ?_⟩
  · have h := lt_of_lt_of_le ht (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg t, norm_nonneg (fineX K.b X)]
  · unfold coarseQ
    rw [magField_fine]
    exact him t (lt_of_lt_of_le ht (min_le_left _ _)).le f.1 f.2

end YMFlow.Lib.Ward
