module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.PK2
public import YMFlow.Lib.Ward.Ward12

/-!
# YMFlow.Lib.Ward.PK3

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Flt`
- `YMFlow.M3.Proofs.Ward.JG`
- `YMFlow.M3.Proofs.Ward.Cpl`
- `YMFlow.M3.Proofs.Ward.CplS`
- `YMFlow.M3.Proofs.Ward.JV`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε)

theorem magField_fine (b : ℕ) (X : Lie N) (t : ℝ) : magField (fineX b X) t = magField X (t / (b : ℝ) ^ 2) := by
  funext e
  unfold magField fineX
  split_ifs
  · rw [smul_smul]; congr 2; ring
  · rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The coarse points. -/
def CoP (b : ℕ) (x : Pt ℤ) : Prop := coarseZ b (YMFlow.Lib.Misc.cellOf b x) = x

instance  instDecidableCoP (b : ℕ) (x : Pt ℤ) : Decidable (CoP b x) := inferInstanceAs (Decidable (_ = _))

theorem dvZ_coarse {b : ℕ} (hb : 0 < b) (y : Pt ℤ) : YMFlow.Lib.Misc.cellOf b (coarseZ b y) = y := by
  funext i
  simp only [YMFlow.Lib.Misc.cellOf, coarseZ]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')

theorem coP_coarse {b : ℕ} (hb : 0 < b) (y : Pt ℤ) : CoP b (coarseZ b y) := by unfold CoP; rw [dvZ_coarse hb]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem gS_coarse {b : ℕ} (hb : 0 < b) (x y : Pt ℤ) (Z : Lie N) (s : ℝ) :
    YMFlow.Lib.Taylor.gS x Z s (coarseZ b y) = if CoP b x then YMFlow.Lib.Taylor.gS (YMFlow.Lib.Misc.cellOf b x) Z s y else 1 := by
  split_ifs with h
  · by_cases e : y = YMFlow.Lib.Misc.cellOf b x
    · subst e; unfold CoP at h; rw [h]; simp [YMFlow.Lib.Taylor.gS]
    · rw [YMFlow.Lib.Taylor.gS_off _ _ e, YMFlow.Lib.Taylor.gS_off _ _ fun q => e (by rw [← q, dvZ_coarse hb])]
  · exact YMFlow.Lib.Taylor.gS_off _ _ fun q => h (q ▸ coP_coarse hb y)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The links moved by the gauge transformation at `x`. -/
def sJ (b : ℕ) (x : Pt ℤ) : Finset JLink := (YMFlow.Lib.Misc.sL x).disjSum (if CoP b x then YMFlow.Lib.Misc.sL (YMFlow.Lib.Misc.cellOf b x) else ∅)

/-- The gauge vector fields of the joint space. -/
def vJ (b : ℕ) (X : Lie N) : JLink → GLab N → ℝ → Lie N → Lie N
  | .inl k, φ, t => vL (fineX b X) k φ t
  | .inr k, φ, t => if CoP b φ.1 then vL X k (YMFlow.Lib.Misc.cellOf b φ.1, φ.2) t else fun _ => 0

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The curves of the two lattices together. -/
theorem joint_curve (t : ℝ) (φ : GLab N) : ∃ S : Set (JLink → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S,
    ∃ c : ℝ → (sJ K.b φ.1 → Lie N), c 0 = 0 ∧ HasDerivAt c (fun k => vJ K.b X k.1 φ t (A k.1)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), transField (fineX K.b X) t (jFine (A + YMFlow.Lib.Taylor.extK (sJ K.b φ.1) (c s))) =
          gaugeAct (YMFlow.Lib.Taylor.gS φ.1 (lieBasis N φ.2) s) (transField (fineX K.b X) t (jFine A)) ∧
        transField X t (jCoarse (A + YMFlow.Lib.Taylor.extK (sJ K.b φ.1) (c s))) =
          gaugeAct (fun y => YMFlow.Lib.Taylor.gS φ.1 (lieBasis N φ.2) s (coarseZ K.b y)) (transField X t (jCoarse A)) := by
  obtain ⟨S1, hS1, h1⟩ := YMFlow.Lib.Taylor.curve_exists (fineX K.b X) t φ.1 (lieBasis N φ.2)
  obtain ⟨S2, hS2, h2⟩ := YMFlow.Lib.Taylor.curve_exists X t (YMFlow.Lib.Misc.cellOf K.b φ.1) (lieBasis N φ.2)
  let G1 : Set (JLink → Lie N) := {A | ∀ k ∈ YMFlow.Lib.Misc.sL φ.1, ∀ B : Field ℤ (Lie N), B k = jFine A k →
    transDA (fineX K.b X) t B (Pi.single φ.1 (lieBasis N φ.2)) k = vL (fineX K.b X) k φ t (jFine A k)}
  let G2 : Set (JLink → Lie N) := {A | ∀ k ∈ YMFlow.Lib.Misc.sL (YMFlow.Lib.Misc.cellOf K.b φ.1), ∀ B : Field ℤ (Lie N), B k = jCoarse A k →
    transDA X t B (Pi.single (YMFlow.Lib.Misc.cellOf K.b φ.1) (lieBasis N φ.2)) k = vL X k (YMFlow.Lib.Misc.cellOf K.b φ.1, φ.2) t (jCoarse A k)}
  have hG1 : YMFlow.Lib.Taylor.SliceNhd G1 0 := fun m F => (YMFlow.Lib.Misc.sL φ.1).eventually_all.2 fun k _ =>
    sliceNhd_coord (Ix := JLink) (.inl k) (eventually_transDA (fineX K.b X) t k φ) m F
  have hG2 : YMFlow.Lib.Taylor.SliceNhd G2 0 := fun m F => (YMFlow.Lib.Misc.sL (YMFlow.Lib.Misc.cellOf K.b φ.1)).eventually_all.2 fun k _ =>
    sliceNhd_coord (Ix := JLink) (.inr k) (eventually_transDA X t k (YMFlow.Lib.Misc.cellOf K.b φ.1, φ.2)) m F
  have hT1 : YMFlow.Lib.Taylor.SliceNhd {A : JLink → Lie N | jFine A ∈ S1} 0 := fun m F => by
    filter_upwards [hS1 m fun i => jFine (F i)] with y hy
    have e : jFine (0 + ∑ i, y i • F i) = 0 + ∑ i, y i • jFine (F i) := by funext k; simp [jFine]
    show jFine _ ∈ S1
    rw [e]; exact hy
  have hT2 : YMFlow.Lib.Taylor.SliceNhd {A : JLink → Lie N | jCoarse A ∈ S2} 0 := fun m F => by
    filter_upwards [hS2 m fun i => jCoarse (F i)] with y hy
    have e : jCoarse (0 + ∑ i, y i • F i) = 0 + ∑ i, y i • jCoarse (F i) := by funext k; simp [jCoarse]
    show jCoarse _ ∈ S2
    rw [e]; exact hy
  refine ⟨_, (hG1.inter hG2).inter (hT1.inter hT2), ?_⟩
  rintro A ⟨⟨g1, g2⟩, a1, a2⟩
  obtain ⟨c1, c10, c1d, c1e⟩ := h1 _ a1
  obtain ⟨c2, c20, c2d, c2e⟩ := h2 _ a2
  let C : ℝ → JLink → Lie N := fun s => Sum.elim (YMFlow.Lib.Taylor.extK _ (c1 s)) (if CoP K.b φ.1 then YMFlow.Lib.Taylor.extK _ (c2 s) else 0)
  have hC : ∀ s i, i ∉ sJ K.b φ.1 → C s i = 0 := by
    rintro s (k | k) hk
    · exact dif_neg fun q => hk (Finset.inl_mem_disjSum.2 q)
    · show (if CoP K.b φ.1 then YMFlow.Lib.Taylor.extK _ (c2 s) else 0) k = 0
      split_ifs with h
      · exact dif_neg fun q => hk (Finset.inr_mem_disjSum.2 (by rw [if_pos h]; exact q))
      · rfl
  have hE : ∀ s, YMFlow.Lib.Taylor.extK (sJ K.b φ.1) (fun k => C s k.1) = C s := fun s => by
    funext i
    by_cases h : i ∈ sJ K.b φ.1
    · simp [YMFlow.Lib.Taylor.extK, h]
    · rw [hC s i h]; simp [YMFlow.Lib.Taylor.extK, h]
  refine ⟨fun s k => C s k.1, ?_, ?_, ?_⟩
  · funext k
    obtain ⟨k | k, hk⟩ := k
    · simp [C, c10, YMFlow.Lib.Taylor.extK_zero]
    · simp [C, c20, YMFlow.Lib.Taylor.extK_zero]
  · refine hasDerivAt_pi.2 fun k => ?_
    obtain ⟨k | k, hk⟩ := k
    · have hk' := Finset.inl_mem_disjSum.1 hk
      have hd := (hasDerivAt_pi.1 c1d) ⟨k, hk'⟩
      have e : (fun s => C s (.inl k)) = fun s => c1 s ⟨k, hk'⟩ := by funext s; simp [C, YMFlow.Lib.Taylor.extK, hk']
      have e' : vJ K.b X (.inl k) φ t (A (.inl k)) = vL (fineX K.b X) k φ t (jFine A k) := rfl
      simp only
      rw [e, e', ← g1 k hk' (jFine A) rfl]
      exact hd
    · have hk' := Finset.inr_mem_disjSum.1 hk
      by_cases h : CoP K.b φ.1
      · rw [if_pos h] at hk'
        have hd := (hasDerivAt_pi.1 c2d) ⟨k, hk'⟩
        have e : (fun s => C s (.inr k)) = fun s => c2 s ⟨k, hk'⟩ := by funext s; simp [C, YMFlow.Lib.Taylor.extK, hk', h]
        have e' : vJ K.b X (.inr k) φ t (A (.inr k)) = vL X k (YMFlow.Lib.Misc.cellOf K.b φ.1, φ.2) t (jCoarse A k) := by
          simp only [vJ, if_pos h]; rfl
        simp only
        rw [e, e', ← g2 k hk' (jCoarse A) rfl]
        exact hd
      · rw [if_neg h] at hk'; exact absurd hk' (Finset.notMem_empty _)
  · filter_upwards [c1e, c2e] with s q1 q2
    rw [hE]
    refine ⟨q1, ?_⟩
    by_cases h : CoP K.b φ.1
    · have e : jCoarse (A + C s) = jCoarse A + YMFlow.Lib.Taylor.extK _ (c2 s) := by
        funext k; simp [jCoarse, C, h]
      rw [e, q2]
      congr 1
      funext y
      rw [gS_coarse (YMFlow.Lib.Misc.K_b_pos K), if_pos h]
    · have e : jCoarse (A + C s) = jCoarse A := by funext k; simp [jCoarse, C, h]
      have e' : (fun y => YMFlow.Lib.Taylor.gS φ.1 (lieBasis N φ.2) s (coarseZ K.b y)) = (1 : Gauge ℤ N) := by
        funext y; rw [gS_coarse (YMFlow.Lib.Misc.K_b_pos K), if_neg h]; rfl
      rw [e, e', YMFlow.Lib.Taylor.gaugeAct_one]

theorem cpT_inv {τ : ℝ} (hτ : CpTau K X τ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) (φ : GLab N) :
    ∃ S : Set (JLink → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S, ∃ c : ℝ → (sJ K.b φ.1 → Lie N),
      c 0 = 0 ∧ HasDerivAt c (fun k => vJ K.b X k.1 φ t (A k.1)) 0 ∧
        ∀ᶠ s in 𝓝 (0 : ℝ), cpT K X f t (A + YMFlow.Lib.Taylor.extK (sJ K.b φ.1) (c s)) = cpT K X f t A := by
  obtain ⟨S, hS, h⟩ := joint_curve K X t φ
  refine ⟨_, hS.inter (sliceNhd_flB K X t f), ?_⟩
  rintro A ⟨hA, hfl⟩
  obtain ⟨c, c0, cd, ce⟩ := h A hA
  refine ⟨c, c0, cd, ce.mono fun s hs => ?_⟩
  unfold cpT
  rw [hs.1, hs.2, coarseQ_gauge K (hτ.fl t ht) hfl]
  exact rho_gauge _ _ _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem phT_fine {b : ℕ} (hb : 0 < b) (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    YMFlow.Lib.Taylor.phT (fineX b X) t (coarseZ b u) y = YMFlow.Lib.Taylor.phT X t u ((b : ℝ)⁻¹ • y) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold YMFlow.Lib.Taylor.phT YMFlow.Lib.SUChart.Ex fineX
  rw [YMFlow.Lib.SUChart.adMat_smul, smul_smul]
  congr 2
  simp only [coarseZ, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem cpT_cv {τ : ℝ} (hτ : CpTau K X τ) (u : Pt ℤ) (f : Link ℤ) {t : ℝ} (ht : |t| < τ) :
    ∃ S : Set (JLink → Lie N), YMFlow.Lib.Taylor.SliceNhd S 0 ∧ ∀ A ∈ S, cpT K X (YMFlow.Lib.Misc.tl u f) t A =
      cpT K X f t fun i => YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((jointLinkSites K.b).pos i)) (A ((jointLinkSites K.b).shift u i)) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  let L : (JLink → Lie N) → JLink → Lie N := fun A i =>
    YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((jointLinkSites K.b).pos i)) (A ((jointLinkSites K.b).shift u i))
  have hL : ∀ {m : ℕ} (F : Fin m → JLink → Lie N) (y : Fin m → ℝ), L (0 + ∑ i, y i • F i) = 0 + ∑ i, y i • L (F i) := by
    intro m F y
    funext i
    simp only [L, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine ⟨{A | FlB K (fineX K.b X) t f (jFine (L A))}, fun m F => ?_, fun A hA => ?_⟩
  · have := sliceNhd_flB K X t f m fun i => L (F i)
    filter_upwards [this] with y hy
    show FlB K _ t f (jFine (L _))
    rw [hL]; exact hy
  · have e1 : jFine (L A) = YMFlow.Lib.Taylor.trP (fineX K.b X) t (coarseZ K.b u) (jFine A) := by
      funext e
      show YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u ((K.b : ℝ)⁻¹ • midpt e)) _ = matAct _ _
      rw [phT_fine hb, YMFlow.Lib.SUChart.matActL_apply]; rfl
    have e2 : jCoarse (L A) = YMFlow.Lib.Taylor.trP X t u (jCoarse A) := by
      funext e
      show YMFlow.Lib.SUChart.matActLin (YMFlow.Lib.Taylor.phT X t u (midpt e)) _ = matAct _ _
      rw [YMFlow.Lib.SUChart.matActL_apply]; rfl
    have hg : (fun y => YMFlow.Lib.SUChart.gaugeG (fineX K.b X) (-(t * ((coarseZ K.b u : Pt ℤ) 0 : ℤ))) 0 (coarseZ K.b y)) =
        YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 := by
      funext y
      unfold YMFlow.Lib.SUChart.gaugeG fineX
      rw [smul_smul]
      congr 2
      have : (K.b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      simp only [coarseZ]; push_cast; field_simp; ring
    have h1 : transField X t (jCoarse A) (YMFlow.Lib.Misc.tl u f) =
        gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0) (transField X t (jCoarse (L A))) f := by
      rw [e2, ← YMFlow.Lib.Taylor.translate_transField]; rfl
    have h2 : coarseQ K (transField (fineX K.b X) t (jFine A)) (YMFlow.Lib.Misc.tl u f) =
        gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0) (coarseQ K (transField (fineX K.b X) t (jFine (L A)))) f := by
      rw [coarseQ_shift, YMFlow.Lib.Taylor.translate_transField, ← e1, coarseQ_gauge K (hτ.fl t ht) hA, hg]
    show cpT K X (YMFlow.Lib.Misc.tl u f) t A = cpT K X f t (L A)
    unfold cpT
    rw [h1, h2]
    exact rho_gauge _ _ _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology Matrix.Norms.Frobenius
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (X : Lie N)

/-- The coupling is an action of finite range. -/
theorem fra_cp {τ : ℝ} (hτ : CpTau K X τ) :
    FRA X (jointLinkSites K.b) (sJ K.b) (vJ K.b X) (cpK K) (cpT K X) τ YMFlow.Lib.Misc.tl where
  pos := hτ.pos
  dep := cpT_dep K X
  fin := cpK_fin K
  sm f _ ht n := cpT_sm K X hτ f ht n
  inv f _ ht φ := cpT_inv K X hτ f ht φ
  neg u f := by unfold YMFlow.Lib.Misc.tl; simp
  cv u f _ ht := cpT_cv K X hτ u f ht
  st f _ k ht := cpT_st K X hτ f k ht

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {Ix : Type} [DecidableEq Ix]

theorem dD_add {F G : (Ix → Lie N) → ℝ} {l : List (Ix × Lie N)} (hF : YMFlow.Lib.Taylor.SmL l.length F 0 l) (hG : YMFlow.Lib.Taylor.SmL l.length G 0 l) :
    YMFlow.Lib.Taylor.dD (fun A => F A + G A) 0 l = YMFlow.Lib.Taylor.dD F 0 l + YMFlow.Lib.Taylor.dD G 0 l := by
  have e : YMFlow.Lib.Taylor.sliceX (fun A => F A + G A) 0 (YMFlow.Lib.Taylor.fieldsL l) = YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l) + YMFlow.Lib.Taylor.sliceX G 0 (YMFlow.Lib.Taylor.fieldsL l) := rfl
  rw [YMFlow.Lib.Taylor.dD_eq, YMFlow.Lib.Taylor.dD_eq, YMFlow.Lib.Taylor.dD_eq, e, iteratedFDeriv_add_apply hF hG]; rfl

theorem slice_congr_supp {F G : (Ix → Lie N) → ℝ} (l : List (Ix × Lie N))
    (h : ∀ A : Ix → Lie N, (∀ e, e ∉ l.map Prod.fst → A e = 0) → F A = G A) : YMFlow.Lib.Taylor.sliceX F 0 (YMFlow.Lib.Taylor.fieldsL l) = YMFlow.Lib.Taylor.sliceX G 0 (YMFlow.Lib.Taylor.fieldsL l) :=
  funext fun y => h _ fun e he => by
    rw [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : e ≠ (l.get i).1 := fun q => he (q ▸ List.mem_map_of_mem (List.get_mem l i))
    rw [Pi.smul_apply, YMFlow.Lib.Taylor.fieldsL, YMFlow.Lib.Taylor.atI, Pi.single_eq_of_ne this, smul_zero]

theorem labDeriv_eq (F : (Ix → Lie N) → ℝ) {k : ℕ} (is : Fin k → Ix × LieIdx N) :
    labDeriv F is = YMFlow.Lib.Taylor.dD F 0 ((List.ofFn is).map dL) := by
  rw [List.map_ofFn, ← YMFlow.Lib.Taylor.dD_ofFn_labDeriv]; rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N)

theorem SmL_fineDiff (t : ℝ) (n : ℕ) (l : List (JLink × Lie N)) :
    YMFlow.Lib.Taylor.SmL n (fun A : JLink → Lie N => W.diff (magField X t) (transField X t (jFine A))) 0 l := by
  classical
  let S : Finset (Link ℤ) := (l.map Prod.fst).toFinset.toLeft
  have hF : ∀ i, ∀ e ∉ S, jFine (YMFlow.Lib.Taylor.fieldsL l i) e = 0 := fun i e he => by
    refine Pi.single_eq_of_ne (fun q => he ?_) _
    rw [Finset.mem_toLeft, List.mem_toFinset, q]
    exact List.mem_map_of_mem (List.get_mem l i)
  refine (diff_smooth W X t (fun i => jFine (YMFlow.Lib.Taylor.fieldsL l i)) hF n).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  unfold YMFlow.Lib.Taylor.sliceX
  simp only
  congr 2
  funext e
  simp [jFine]

theorem dD_fineDiff (t : ℝ) {l : List (JLab N)} (hl : l ≠ []) :
    YMFlow.Lib.Taylor.dD (fun A : JLink → Lie N => W.diff (magField X t) (transField X t (jFine A))) 0 (l.map dL) = emb (PhL W X) l t := by
  by_cases h : AllL l
  · have e : l.map dL = ((l.map toF).map dL).map fun a => ((.inl a.1 : JLink), a.2) := by
      conv_lhs => rw [h.eq]
      simp only [List.map_map]; rfl
    rw [e, dD_fine fun A => W.diff (magField X t) (transField X t A),
      (exchange W X t ((l.map toF).map dL) 0).2 (by simpa using hl), emb, if_pos h]
    rfl
  · rw [emb_not h]
    unfold AllL at h
    push Not at h
    obtain ⟨⟨i, α⟩, hi, hl'⟩ := h
    cases i with
    | inl i => exact absurd rfl hl'
    | inr i =>
      refine dD_indep (l.map dL) (a := dL (.inr i, α)) (List.mem_map_of_mem hi) (fun A r => ?_) (SmL_fineDiff W X t _ _)
      have : jFine (A + r • YMFlow.Lib.Taylor.atI (dL ((.inr i : JLink), α)).1 (dL ((.inr i : JLink), α)).2) = jFine A := by
        funext e
        have : YMFlow.Lib.Taylor.atI (Ix := JLink) (.inr i) (lieBasis N α) (.inl e) = 0 := Pi.single_eq_of_ne (by simp) _
        simp only [jFine, Pi.add_apply, Pi.smul_apply, this, smul_zero, add_zero]
      rw [this]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)

/-- The derivatives of `Φ` on the joint space. -/
def PhJ (τ : ℝ) (l : List (JLab N)) (t : ℝ) : ℝ := emb (PhL W0.toLocalTerms (fineX K.b X)) l t + PhF (cpT K X) τ l t

theorem dD_coupling {τ : ℝ} (hτ : CpTau K X τ) {t : ℝ} (ht : |t| < τ) (l : List (JLab N)) :
    YMFlow.Lib.Taylor.SmL (l.map dL).length (fun A => ∑' f, cpT K X f t A) 0 (l.map dL) ∧
      (l ≠ [] → YMFlow.Lib.Taylor.dD (fun A => ∑' f, cpT K X f t A) 0 (l.map dL) = PhF (cpT K X) τ l t) := by
  classical
  have h := fra_cp K X hτ
  let Fs : Finset (Link ℤ) := (l.map Prod.fst).toFinset.biUnion fun i => (cpK_fin K i).toFinset
  have hFs : ∀ f ∉ Fs, ∀ i ∈ l, i.1 ∉ cpK K f := fun f hf i hi q => hf (Finset.mem_biUnion.2
    ⟨i.1, List.mem_toFinset.2 (List.mem_map_of_mem hi), (cpK_fin K i.1).mem_toFinset.2 q⟩)
  have hsum : ∀ A : JLink → Lie N, (∀ e, e ∉ (l.map dL).map Prod.fst → A e = 0) →
      ∑' f, cpT K X f t A = ∑ f ∈ Fs, cpT K X f t A := fun A hA => by
    refine tsum_eq_sum fun f hf => ?_
    rw [cpT_dep K X f t A 0 fun i hi => hA i fun q => ?_, cpT_zero K X hτ f ht]
    rw [List.map_map] at q
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 q
    exact hFs f hf a ha hi
  have hsm : ∀ f ∈ Fs, YMFlow.Lib.Taylor.SmL (l.map dL).length (cpT K X f t) 0 (l.map dL) := fun f _ => h.smL f ht _ _
  refine ⟨?_, fun hl => ?_⟩
  · have := YMFlow.Lib.Taylor.SmL_sum Fs hsm
    unfold YMFlow.Lib.Taylor.SmL at this ⊢
    rw [slice_congr_supp _ hsum]
    exact this
  · rw [dD_congr_supp _ hsum, YMFlow.Lib.Taylor.dD_sum Fs (cpT K X · t) _ _ hsm]
    unfold PhF
    rw [if_pos ht]
    refine (tsum_eq_sum fun f hf => ?_).symm
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact h.dD_off f ht _ (a := dL a) (by simp) (hFs f hf a (by simp))

theorem phi_joint {τ : ℝ} (hτ : CpTau K X τ) {t : ℝ} (ht : |t| < τ) {m : ℕ} (hm : m ≠ 0) (is : Fin m → JLab N) :
    labDeriv (fun A => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) is = PhJ K X W0 τ (List.ofFn is) t := by
  have hl : List.ofFn is ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; exact hm
  have e : (fun A : JLink → Lie N => jointPhiDiff K W0 (magField (fineX K.b X) t) (magField X t)
      (transField (fineX K.b X) t (jFine A)) (transField X t (jCoarse A))) = fun A =>
      W0.toLocalTerms.diff (magField (fineX K.b X) t) (transField (fineX K.b X) t (jFine A)) + ∑' f, cpT K X f t A := by
    funext A
    unfold jointPhiDiff cpT
    refine congrArg _ (tsum_congr fun f => ?_)
    rw [hτ.im t ht f, mul_inv_cancel, YMFlow.Lib.Misc.rho_one (YMFlow.Lib.Misc.K_N_pos K), sub_zero]
  obtain ⟨h1, h2⟩ := dD_coupling K X hτ ht (List.ofFn is)
  rw [labDeriv_eq, e, dD_add (SmL_fineDiff _ _ t _ _) h1, dD_fineDiff _ _ t hl, h2 hl]
  rfl

theorem phiV_joint {τ : ℝ} (hτ : CpTau K X τ) {m : ℕ} (hm : m ≠ 0) (is : Fin m → JLab N) :
    T3.mk (jointPhiVert K W0 X is) = tT (PhJ K X W0 τ (List.ofFn is)) := by
  rw [← tT_congr ((fra_cp K X hτ).ev_lt.mono fun t ht => phi_joint K X W0 hτ ht hm is)]
  rfl

end YMFlow.Lib.Ward
