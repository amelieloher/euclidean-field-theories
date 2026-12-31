module

public import YMFlow.M3.Proofs.Compare.Wts
public import YMFlow.M3.Proofs.Compare.GsSize

/-!
# l.compare: the leads of the lines (B:526, Step 4)

`hs_lead`: a line `lineLead f` with functions `f` of the size `S` has the size `S`. `gL`: the lead of `𝕊G̊_R𝕊*`. `hsf_mul`: products of functions
of given sizes.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The functions of a lead. -/
abbrev LF (N : ℕ) : Type := Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- The length of a site as a function of its type. -/
@[expose] def stl (b : ℕ) : TwoVertices.STyp → ℝ := Sum.elim (gsTl b) fun _ => 1

/-- The direction of a site as a function of its type. -/
@[expose] def sdr : TwoVertices.STyp → Option Dir := Sum.elim (fun τ => some τ.2.2) fun _ => none

theorem sLen_eq (s : JSite) : sLen b s = stl b (sType b s) := by
  rcases s with e | x
  · exact jlen_eq_tl e
  · rfl

theorem sDir_eq (s : JSite) : sDir s = sdr (sType b s) := by
  rcases s with e | x
  · exact congrArg some (jdir_eq_tl e)
  · rfl

theorem stl_bd (hb : 0 < b) (τ : TwoVertices.STyp) : |stl b τ| ≤ 1 := by
  rcases τ with τ | τ
  · obtain ⟨h0, h1⟩ := gsTl_bd hb τ
    exact abs_le.2 ⟨by show -1 ≤ gsTl b τ; linarith, h1⟩
  · exact (abs_one (α := ℝ)).le

/-- The coefficients of a lead in transport frames. -/
theorem lead_fc (f : LF N) (R : ℝ) (j : Fin 3) (s s' : JSite) (α β : LieIdx N) :
    taylorCoeff j (fun t => (TwoVertices.lineLead b X f R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
      stl b (sType b s) * f (sdr (sType b s)) R j (sType b s') α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s') := by
  let A : TKer N JSite JSite := fun j s s' => sLen b s • fun α β =>
    f (sDir s) R j (sType b s') α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s')
  have e : TwoVertices.lineLead b X f R = TKer.ofFrame X (jointSiteSites b) (jointSiteSites b) fun t s s' => A.eval t s s' := by
    refine congrArg (TKer.ofFrame X (jointSiteSites b) (jointSiteSites b)) (funext fun t => funext fun s => funext fun s' => ?_)
    simp only [TKer.eval, A, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have h1 := YMFlow.Lib.Taylor.tcM_frame_ofFrame X (jointSiteSites b) (jointSiteSites b) (fun t s s' => A.eval t s s') s s'
    (YMFlow.Lib.Taylor.smM_eval A s s') j
  rw [YMFlow.Lib.Taylor.tcM_eval_Scaling A s s' j] at h1
  rw [e, ← sLen_eq, ← sDir_eq]
  exact congrFun (congrFun h1 α) β

/-- **A lead with functions of the size `S` has the size `S`.** -/
theorem hs_lead (hb : 0 < b) {f : LF N} {Sz : ℝ → ℝ} (hS : ∀ R, 2 ≤ R → 0 ≤ Sz R) (hf : ∀ o τ α β, HasSizeFun (fun R j => f o R j τ α β) Sz)
    (hg : ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ o j τ α β x, |f o R j τ α β x| ≤ C * Sz R * (R + enorm4 x) ^ C) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (TwoVertices.lineLead b X f) Sz := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨hS, ⟨fun τ τ' α β R j x => stl b τ * f (sdr τ) R j τ' α β x, fun R _ j s s' α β _ _ => lead_fc f R j s s' α β,
    fun τ τ' α β => hsf_smul (hf _ _ _ _) (fun _ => stl b τ) fun _ _ => stl_bd hb τ⟩, C, fun R hR j s s' α β => ?_⟩
  rw [lead_fc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (stl_bd hb _)).trans (hC R hR _ j _ α β _)

/-- The zero line has every size. -/
theorem hs_zero {Sz : ℝ → ℝ} (h : ∀ R, 2 ≤ R → 0 ≤ Sz R) {F : ℝ → TKer N JSite JSite} (hF : ∀ R, F R = 0) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) F Sz := by
  refine ⟨h, ⟨fun _ _ _ _ _ _ _ => 0, fun R _ j s s' α β _ _ => by rw [hF]; exact sz_frame_zero (fun _ => rfl) j α β, fun _ _ _ _ =>
    ⟨h, 0, fun _ => 0, fun R _ j x _ _ => ⟨contDiffAt_const, fun q => ?_⟩⟩⟩, 0, fun R _ j s s' α β => ?_⟩
  · rw [show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; simp
  · rw [hF, sz_frame_zero (fun _ => rfl) j α β]; simp

/-! ## Products of functions of given sizes -/

/-- **The product with a function of the size `T`**, which does not depend on `t`. -/
theorem hsf_mul {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {g : ℝ → (Dir → ℝ) → ℝ} {Sz T : ℝ → ℝ} (hF : HasSizeFun F Sz)
    (hFs : ∀ R j, 2 ≤ R → ContDiff ℝ ∞ (F R j)) (hT : ∀ R, 2 ≤ R → 0 ≤ T R) (hgs : ∀ R, 2 ≤ R → ContDiff ℝ ∞ (g R)) {B : ℕ → ℝ} (hB : ∀ q, 0 ≤ B q)
    (hg : ∀ R, 2 ≤ R → ∀ q x, enorm4 x ≤ 4 * R → ‖iteratedFDeriv ℝ q (g R) x‖ ≤ B q * T R * R ^ (-(q : ℝ))) :
    HasSizeFun (fun R j x => g R x * F R j x) fun R => T R * Sz R := by
  obtain ⟨hS, C, Cq, h⟩ := hF
  refine ⟨fun R hR => mul_nonneg (hT R hR) (hS R hR), C,
    fun q => ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B i * |Cq (q - i)|, fun R hR j x h1 h2 => ?_⟩
  refine ⟨((hgs R hR).mul (hFs R j hR)).contDiffAt, fun q => ?_⟩
  have hR0 : 0 < R := by linarith
  have hl : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _
  have hS0 := hS R hR
  have hT0 := hT R hR
  refine (norm_iteratedFDeriv_mul_le (hgs R hR) (hFs R j hR) x (n := q) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ q := by rw [Finset.mem_range] at hi; omega
  have e : R ^ (-(i : ℝ)) * R ^ (-((q - i : ℕ) : ℝ)) = R ^ (-(q : ℝ)) := by
    rw [← Real.rpow_add hR0]; congr 1; push_cast [Nat.cast_sub hi']; ring
  have b1 := hg R hR i x h2
  have b2 : ‖iteratedFDeriv ℝ (q - i) (F R j) x‖ ≤ |Cq (q - i)| * Sz R * R ^ (-((q - i : ℕ) : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C :=
    ((h R hR j x h1 h2).2 (q - i)).trans (by gcongr; exact le_abs_self _)
  have hBi := hB i
  calc (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g R) x‖ * ‖iteratedFDeriv ℝ (q - i) (F R j) x‖
      ≤ (q.choose i : ℝ) * (B i * T R * R ^ (-(i : ℝ))) *
          (|Cq (q - i)| * Sz R * R ^ (-((q - i : ℕ) : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C) := by gcongr
    _ = (q.choose i : ℝ) * B i * |Cq (q - i)| * (T R * Sz R) * (R ^ (-(i : ℝ)) * R ^ (-((q - i : ℕ) : ℝ))) * R ^ (2 * (j : ℕ)) *
          (1 + Real.log R) ^ C := by ring
    _ = _ := by rw [e]

/-! ## The lead of `𝕊G̊_R𝕊*` -/

open Classical in
/-- The lead functions of `sG(𝕊G̊_R𝕊*)`, zero far from the annulus. -/
@[expose] def gL (b : ℕ) (X : Lie N) : LF N := fun o R j τ' α β x =>
  if enorm4 x < 5 * R then Option.elim o 0 fun i => Sum.elim (fun τ' => gsTl b τ' * (gsM X j α β * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) *
    gsP j i τ'.2.2 (R⁻¹ • x)) (fun _ => 0) τ' else 0

theorem gL_eq {R : ℝ} (τ τ' : TwoVertices.STyp) (j : Fin 3) (α β : LieIdx N) {x : Dir → ℝ} (hx : enorm4 x < 5 * R) :
    stl b τ * gL b X (sdr τ) R j τ' α β x = gsF b X τ τ' α β R j x := by
  unfold gL
  rw [if_pos hx]
  rcases τ with τ | τ
  · rcases τ' with τ' | τ'
    · show gsTl b τ * (gsTl b τ' * _ * _) = gsTl b τ * gsTl b τ' * _ * _
      ring
    · exact mul_zero _
  · exact mul_zero _

/-- The values of the lead are the functions of a pair of types, with the first one a coarse link. -/
theorem gL_some {R : ℝ} (i : Dir) (τ' : TwoVertices.STyp) (j : Fin 3) (α β : LieIdx N) {x : Dir → ℝ} (hx : enorm4 x < 5 * R) :
    gL b X (some i) R j τ' α β x = gsF b X (.inl (false, 0, i)) τ' α β R j x := by
  have h := gL_eq (b := b) (X := X) (.inl (false, 0, i)) τ' j α β hx
  rw [← h]
  show _ = gsTl b (false, 0, i) * _
  rw [show gsTl b (false, 0, i) = 1 from rfl, one_mul]
  rfl

theorem gL_none (R : ℝ) (τ' : TwoVertices.STyp) (j : Fin 3) (α β : LieIdx N) (x : Dir → ℝ) : gL b X none R j τ' α β x = 0 := by
  unfold gL; split_ifs <;> rfl

theorem gL_hsf (hb : 0 < b) (o : Option Dir) (τ' : TwoVertices.STyp) (α β : LieIdx N) :
    HasSizeFun (fun R j => gL b X o R j τ' α β) fun R => R ^ (-2 : ℝ) := by
  rcases o with _ | i
  · refine ⟨(gs_hsf (X := X) hb τ' τ' α β).1, 0, fun _ => 0, fun R hR j x _ _ => ?_⟩
    have e : gL b X none R j τ' α β = fun _ => 0 := funext fun x => gL_none R τ' j α β x
    dsimp only
    rw [e]
    refine ⟨contDiffAt_const, fun q => ?_⟩
    rw [show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; simp
  · obtain ⟨hS, C, Cq, h⟩ := gs_hsf (X := X) hb (.inl (false, 0, i)) τ' α β
    refine ⟨hS, C, Cq, fun R hR j x h1 h2 => ?_⟩
    have e : gL b X (some i) R j τ' α β =ᶠ[nhds x] gsF b X (.inl (false, 0, i)) τ' α β R j := by
      filter_upwards [Lib.Misc.continuous_enorm4.continuousAt.eventually (gt_mem_nhds (show enorm4 x < 5 * R by linarith))] with y hy
      exact gL_some i τ' j α β hy
    obtain ⟨h3, h4⟩ := h R hR j x h1 h2
    refine ⟨h3.congr_of_eventuallyEq e, fun q => ?_⟩
    rw [(e.iteratedFDeriv ℝ q).eq_of_nhds]
    exact h4 q

end YMFlow.M3.Proofs.Compare
