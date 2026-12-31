module

public import YMFlow.M3.Proofs.Compare.Lead

/-!
# l.compare: the line of `ℳ_c` from the coarse points, with a factor (Step 4)

`𝓘₀` is absorbed into the vertex, so that the line starts at a coarse point. The line `g ℳ_c`, `g` a function of the displacement, is by
definition a lead `|s| f(direction of s)` (`mcL`), with no remainder; its size is the product of those of `g` and `ℳ_c` (`hs_mcL`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The extensions of a family of the class `O_a` have the size `R^{a-4}`. -/
theorem hsf_of_dbound {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {a : ℝ} {C : ℝ} (hC0 : 0 ≤ C) {Kq : Fin 3 → ℕ → ℝ} (hK : ∀ j q, 0 ≤ Kq j q)
    (hD : ∀ R, 2 ≤ R → ∀ j : Fin 3, DBound (a + 2 * (j : ℕ)) C R (Kq j) (F R j)) : HasSizeFun F fun R => R ^ a := by
  refine ⟨fun R hR => Real.rpow_nonneg (by linarith) _, C, fun q => (∑ j : Fin 3, Kq j q) * 8 ^ (|a| + 4 + q) * 4 ^ C, fun R hR j x h1 h2 => ?_⟩
  obtain ⟨hd1, hd2⟩ := hD R hR j
  refine ⟨hd1.contDiffAt, fun q => (hd2 q x).trans ?_⟩
  have hR0 : 0 < R := by linarith
  have hjle : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hp : |a + 2 * (j : ℕ) - q| ≤ |a| + 4 + q := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> linarith
  have hW := sz_wt_rpow hR h1 h2 (a + 2 * (j : ℕ) - q)
  have hL := sz_lrw_le hR h2 C hC0
  have h8 : (8 : ℝ) ^ |a + 2 * (j : ℕ) - q| ≤ 8 ^ (|a| + 4 + q) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have hRp : R ^ (a + 2 * (j : ℕ) - q) = R ^ a * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1; push_cast; ring
  have hKq : Kq j q ≤ ∑ j : Fin 3, Kq j q := Finset.single_le_sum (f := fun j => Kq j q) (fun j _ => hK j q) (Finset.mem_univ j)
  have hS : 0 ≤ ∑ j : Fin 3, Kq j q := Finset.sum_nonneg fun j _ => hK j q
  have hLR0 : 0 ≤ LRw R x ^ C := Real.rpow_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg x]))) _
  have hW0 : 0 ≤ Wt x ^ (a + 2 * (j : ℕ) - q) := Real.rpow_nonneg (by linarith [one_le_Wt x]) _
  have hlog : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Lib.Taylor.one_le_one_add_log hR]) _
  calc Kq j q * Wt x ^ (a + 2 * (j : ℕ) - q) * LRw R x ^ C
      ≤ (∑ j : Fin 3, Kq j q) * (8 ^ |a + 2 * (j : ℕ) - q| * R ^ (a + 2 * (j : ℕ) - q)) * (4 ^ C * (1 + Real.log R) ^ C) :=
        mul_le_mul (mul_le_mul hKq hW hW0 hS) hL hLR0 (mul_nonneg hS (by positivity))
    _ ≤ (∑ j : Fin 3, Kq j q) * (8 ^ (|a| + 4 + q) * R ^ (a + 2 * (j : ℕ) - q)) * (4 ^ C * (1 + Real.log R) ^ C) := by gcongr
    _ = _ := by rw [hRp]; ring

open Classical in
/-- A joint link of a given type. -/
@[expose] def jrep (b : ℕ) (τ : Bool × Pt ℤ × Dir) : JLink := if h : ∃ e, jType b e = τ then h.choose else .inr (0, 0)

theorem jrep_typ (e : JLink) : JSpace.joint.typ b e = JSpace.joint.typ b (jrep b (jType b e)) := by
  have h : ∃ e', jType b e' = jType b e := ⟨e, rfl⟩
  have h2 : jType b (jrep b (jType b e)) = jType b e := by unfold jrep; rw [dif_pos h]; exact h.choose_spec
  change ((jType b e).1, (jType b e).2.1, some (jType b e).2.2) =
    ((jType b (jrep b (jType b e))).1, (jType b (jrep b (jType b e))).2.1, some (jType b (jrep b (jType b e))).2.2)
  rw [h2]

/-- The functions of `ℳ_c`. -/
abbrev FnT (N : ℕ) : Type := ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- The lead functions of the line `g ℳ_c`. -/
@[expose] def mcF (b : ℕ) (X : Lie N) (Mc : ℝ → TKer N (Pt ℤ) JLink) (Fn : FnT N) (g : ℝ → (Dir → ℝ) → ℝ) : LF N := fun o R j τ α β x =>
  Option.elim o (Sum.elim (fun τ' => g R x * extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b τ') α β x) (fun _ => 0) τ) fun _ => 0

/-- The line `g ℳ_c` from the points. -/
@[expose] def mcL (b : ℕ) (X : Lie N) (Mc : ℝ → TKer N (Pt ℤ) JLink) (Fn : FnT N) (g : ℝ → (Dir → ℝ) → ℝ) (R : ℝ) : TKer N JSite JSite :=
  TwoVertices.lineLead b X (mcF b X Mc Fn g) R

/-- The value of the line in transport frames. -/
@[expose] def mcFr (b : ℕ) (X : Lie N) (Mc : ℝ → TKer N (Pt ℤ) JLink) (Fn : FnT N) (g : ℝ → (Dir → ℝ) → ℝ) (R t : ℝ) (s s' : JSite)
    (x : Dir → ℝ) : LieEnd N :=
  sLen b s • ∑ j : Fin 3, (t ^ (j : ℕ)) • (show LieEnd N from fun α β => mcF b X Mc Fn g (sDir s) R j (sType b s') α β x)

section Data

variable {Mc : ℝ → TKer N (Pt ℤ) JLink} {Fn : FnT N} {C : ℝ} {Cq : ℕ → ℝ} {A : ℕ → ℝ} {g : ℝ → (Dir → ℝ) → ℝ} {T : ℝ → ℝ} {B : ℕ → ℝ}

/-- The hypotheses on `ℳ_c` and the factor `g`, of the size `T`. -/
structure McOk (b : ℕ) (X : Lie N) (Mc : ℝ → TKer N (Pt ℤ) JLink) (Fn : FnT N) (C : ℝ) (Cq A : ℕ → ℝ) : Prop where
  cls : IsClassO X (JSpace.coarseP.sites b) (JSpace.joint.sites b) (JSpace.coarseP.typ b) (JSpace.joint.typ b) 1 Mc
  hC : 1 ≤ C
  hCq : ∀ q, 0 ≤ Cq q
  hd : CData X (JSpace.coarseP.sites b) (JSpace.joint.sites b) (JSpace.coarseP.typ b) (JSpace.joint.typ b) 1 Mc C Cq Fn
  hA0 : ∀ i, 0 ≤ A i
  hA : ∀ i v, ‖iteratedFDeriv ℝ i chi v‖ ≤ A i * Wt v ^ ((0 : ℝ) - i)

theorem mcOk_of (h : IsClassO X (JSpace.coarseP.sites b) (JSpace.joint.sites b) (JSpace.coarseP.typ b) (JSpace.joint.typ b) 1 Mc) :
    ∃ Fn C Cq A, McOk b X Mc Fn C Cq A := by
  obtain ⟨C, Cq, Fn, h1, h2, h3⟩ := isClassO_data h
  obtain ⟨A, h4, h5⟩ := chi_bound
  exact ⟨Fn, C, Cq, A, h, h1, h2, h3, h4, h5⟩

theorem mc_dbound (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (r : JLink) (α β : LieIdx N) :
    DBound ((-3 : ℝ) + 2 * (j : ℕ)) C R (extK A Cq ((-3 : ℝ) + 2 * (j : ℕ)) C C) (extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) r α β) := by
  have h1 := (extG_spec X hb .coarseP .joint 1 Mc h.hC h.hCq h.hd h.hA0 h.hA hR).1 j (0 : Pt ℤ) r α β
  have e : (((1 : ℤ) : ℝ) - 4 + 2 * (j : ℕ)) = -3 + 2 * (j : ℕ) := by push_cast; ring
  rwa [e] at h1

/-- The coefficients of `ℳ_c` in transport frames. -/
theorem mc_fc (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (y : Pt ℤ) (e : JLink) (α β : LieIdx N) :
    YMFlow.Lib.Taylor.fc X ptSites (jointLinkSites b) (Mc R) j y e α β =
      extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b (jType b e)) α β (ptR y - (jointLinkSites b).pos e) := by
  have hb0 : 0 < b := hb
  have hL := sok_jointLink hb0
  have hs' : (jointLinkSites b).shift y ((jointLinkSites b).shift (-y) e) = e := by have := hL.neg (-y) e; rwa [neg_neg] at this
  have hy : ptSites.shift y (0 : Pt ℤ) = y := zero_add y
  have h1 := fc_shift YMFlow.Lib.Torus.shiftPos_pt hL.pos (h.cls.1 R hR).1 (h.cls.1 R hR).2 y (0 : Pt ℤ) ((jointLinkSites b).shift (-y) e) j
  rw [hs', hy] at h1
  have h2 := (extG_spec X hb .coarseP .joint 1 Mc h.hC h.hCq h.hd h.hA0 h.hA hR).2 j (0 : Pt ℤ) ((jointLinkSites b).shift (-y) e)
    (jrep b (jType b e)) ((typ_shift (b := b) JSpace.joint (-y) e).trans (jrep_typ e)) α β
  have h3 := congrFun (congrFun h1 α) β
  refine h3.trans (h2.trans (congrArg _ ?_))
  show ptR (0 : Pt ℤ) - (jointLinkSites b).pos ((jointLinkSites b).shift (-y) e) = _
  have e1 : ptR (-y) = -ptR y := funext fun i => by simp [ptR]
  have e0 : ptR (0 : Pt ℤ) = 0 := funext fun i => by simp [ptR]
  rw [hL.pos, e1, e0]; abel

theorem pos_coarse (hb : 1 ≤ b) (y : Pt ℤ) : (jointSiteSites b).pos (.inr (coarseZ b y)) = ptR y := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  funext i
  show (b : ℝ)⁻¹ * ((coarseZ b y i : ℤ) : ℝ) = (y i : ℝ)
  simp only [coarseZ]; push_cast; field_simp

/-- **The entries of the line**: at a coarse point they are those of `ℳ_c` times the factor. -/
theorem mcL_at (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) (g : ℝ → (Dir → ℝ) → ℝ) {R : ℝ} (hR : 2 ≤ R) (y : Pt ℤ) (e : JLink) (α β : LieIdx N) :
    lin (mcL b X Mc Fn g R) ![(.inr (coarseZ b y), α), (.inl e, β)] =
      g R (ptR y - (jointLinkSites b).pos e) • tl (Mc R).lab (y, α) (e, β) := by
  refine T3.ext fun n => ?_
  show mcL b X Mc Fn g R n (.inr (coarseZ b y)) (.inl e) α β = g R _ * Mc R n y e α β
  conv_rhs => rw [← ofFrame_frPoly X ptSites (jointLinkSites b) (Mc R)]
  show taylorCoeff n (fun t => (Upsilon X t ((jointSiteSites b).pos (.inr (coarseZ b y))) ((jointLinkSites b).pos e) *
    mcFr b X Mc Fn g R t (.inr (coarseZ b y)) (.inl e) ((jointSiteSites b).pos (.inr (coarseZ b y)) - (jointLinkSites b).pos e)) α β) =
    g R _ * taylorCoeff n (fun t => (Upsilon X t (ptR y) ((jointLinkSites b).pos e) * frPoly X ptSites (jointLinkSites b) (Mc R) t y e) α β)
  rw [pos_coarse hb, ← YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  refine congrArg (taylorCoeff n) (funext fun t => ?_)
  have e2 : mcFr b X Mc Fn g R t (.inr (coarseZ b y)) (.inl e) (ptR y - (jointLinkSites b).pos e) =
      g R (ptR y - (jointLinkSites b).pos e) • frPoly X ptSites (jointLinkSites b) (Mc R) t y e := by
    funext α' β'
    simp only [mcFr, frPoly, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, mc_fc hb h hR]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (1 : ℝ) * (t ^ (j : ℕ) * (g R _ * extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b (jType b e)) α' β' _)) = _
    rw [one_mul]; exact mul_left_comm _ _ _
  show (Upsilon X t (ptR y) ((jointLinkSites b).pos e) * mcFr b X Mc Fn g R t (.inr (coarseZ b y)) (.inl e) (ptR y - (jointLinkSites b).pos e)) α β =
    g R (ptR y - (jointLinkSites b).pos e) * (Upsilon X t (ptR y) ((jointLinkSites b).pos e) * frPoly X ptSites (jointLinkSites b) (Mc R) t y e) α β
  rw [e2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- The line vanishes where the factor vanishes, and at the pairs of two points. -/
theorem mcL_zero (b : ℕ) (X : Lie N) (Mc : ℝ → TKer N (Pt ℤ) JLink) (Fn : FnT N) (g : ℝ → (Dir → ℝ) → ℝ) (R : ℝ) (p q : JSlot N)
    (h : g R ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1) = 0 ∨ ∃ x, q.1 = .inr x) : lin (mcL b X Mc Fn g R) ![p, q] = 0 := by
  have h0 : ∀ j α β, mcF b X Mc Fn g (sDir p.1) R j (sType b q.1) α β ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1) = 0 := fun j α β => by
    unfold mcF
    rcases h with h | ⟨x, h⟩
    · rcases sDir p.1 with _ | o
      · rcases sType b q.1 with τ | τ
        · show g R _ * _ = 0
          rw [h, zero_mul]
        · rfl
      · rfl
    · rw [h]
      rcases sDir p.1 with _ | o <;> rfl
  refine T3.ext fun n => ?_
  have e1 : ∀ t : ℝ, mcFr b X Mc Fn g R t p.1 q.1 ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1) = 0 := fun t => by
    unfold mcFr
    rw [Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    funext α β
    exact (congrArg (t ^ (j : ℕ) * ·) (h0 j α β)).trans (mul_zero _)
  show taylorCoeff n (fun t => (Upsilon X t ((jointSiteSites b).pos p.1) ((jointSiteSites b).pos q.1) *
    mcFr b X Mc Fn g R t p.1 q.1 ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1)) p.2 q.2) = 0
  have e : ∀ t : ℝ, (Upsilon X t ((jointSiteSites b).pos p.1) ((jointSiteSites b).pos q.1) *
      mcFr b X Mc Fn g R t p.1 q.1 ((jointSiteSites b).pos p.1 - (jointSiteSites b).pos q.1)) p.2 q.2 = 0 := fun t => by
    rw [e1, Matrix.mul_zero]; rfl
  rw [funext e]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n

/-- **The functions of the line have the size `T R⁻³`.** -/
theorem mcF_hsf (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) (hT : ∀ R, 2 ≤ R → 0 ≤ T R) (hgs : ∀ R, 2 ≤ R → ContDiff ℝ ∞ (g R)) (hB : ∀ q, 0 ≤ B q)
    (hg : ∀ R, 2 ≤ R → ∀ q x, enorm4 x ≤ 4 * R → ‖iteratedFDeriv ℝ q (g R) x‖ ≤ B q * T R * R ^ (-(q : ℝ))) (o : Option Dir)
    (τ : TwoVertices.STyp) (α β : LieIdx N) : HasSizeFun (fun R j => mcF b X Mc Fn g o R j τ α β) fun R => T R * R ^ (-3 : ℝ) := by
  have hz : HasSizeFun (fun _ _ _ => 0) fun R => T R * R ^ (-3 : ℝ) := by
    refine ⟨fun R hR => mul_nonneg (hT R hR) (Real.rpow_nonneg (by linarith) _), 0, fun _ => 0, fun R _ j x _ _ => ⟨contDiffAt_const, fun q => ?_⟩⟩
    rw [show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; simp
  rcases o with _ | o
  · rcases τ with τ | τ
    · exact hsf_mul (F := fun R j => extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b τ) α β)
        (hsf_of_dbound (by linarith [h.hC]) (fun j q => extK_nonneg h.hA0 h.hCq _ (by linarith [h.hC]) q) fun R hR j => mc_dbound hb h hR j _ α β)
        (fun R j hR => (mc_dbound hb h hR j _ α β).1) hT hgs hB hg
    · exact hz
  · exact hz

theorem mcF_glob (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) (hT : ∀ R, 2 ≤ R → 0 ≤ T R) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hg : ∀ R, 2 ≤ R → ∀ x, |g R x| ≤ B₀ * T R) : ∃ D : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ o j τ α β x,
      |mcF b X Mc Fn g o R j τ α β x| ≤ D * (T R * R ^ (-3 : ℝ)) * (R + enorm4 x) ^ D := by
  set K : ℝ := ∑ j : Fin 3, extK A Cq ((-3 : ℝ) + 2 * (j : ℕ)) C C 0
  have hKj : ∀ j : Fin 3, 0 ≤ extK A Cq ((-3 : ℝ) + 2 * (j : ℕ)) C C 0 := fun j => extK_nonneg h.hA0 h.hCq _ (by linarith [h.hC]) 0
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hKj j
  have hC0 : 0 ≤ C := by linarith [h.hC]
  set D : ℝ := B₀ * K + (7 + C + 3)
  have hD : 0 ≤ D := by positivity
  refine ⟨D, fun R hR o j τ α β x => ?_⟩
  have hY : 1 ≤ R + enorm4 x := by linarith [YMFlow.Lib.Misc.enorm4_nonneg x]
  have hT0 := hT R hR
  have hr : 0 ≤ R ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h0 : 0 ≤ D * (T R * R ^ (-3 : ℝ)) * (R + enorm4 x) ^ D := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  rcases o with _ | o
  · rcases τ with τ | τ
    · show |g R x * extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b τ) α β x| ≤ _
      have h1 := (mc_dbound hb h hR j (jrep b τ) α β).2 0 x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h1
      have h2 := sz_glob hR x ((-3 : ℝ) + 2 * (j : ℕ)) hC0 (-3)
      have hj : |(-3 : ℝ) + 2 * (j : ℕ)| ≤ 7 := by
        have hjle : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      have h3 : (R + enorm4 x) ^ (|(-3 : ℝ) + 2 * (j : ℕ)| + C + |(-3 : ℝ)|) ≤ (R + enorm4 x) ^ D := by
        refine Real.rpow_le_rpow_of_exponent_le hY ?_
        have : |(-3 : ℝ)| = 3 := by norm_num
        simp only [D]; rw [this]; nlinarith [mul_nonneg hB₀ hK]
      have hKle : extK A Cq ((-3 : ℝ) + 2 * (j : ℕ)) C C 0 ≤ K :=
        Finset.single_le_sum (f := fun j : Fin 3 => extK A Cq ((-3 : ℝ) + 2 * (j : ℕ)) C C 0) (fun j _ => hKj j) (Finset.mem_univ j)
      have h4 : |extG X b .coarseP .joint Mc Fn R j (0 : Pt ℤ) (jrep b τ) α β x| ≤ K * (R ^ (-3 : ℝ) * (R + enorm4 x) ^ D) := by
        refine h1.trans ?_
        rw [mul_assoc]
        refine mul_le_mul hKle (h2.trans (mul_le_mul_of_nonneg_left h3 hr)) ?_ hK
        exact mul_nonneg (Real.rpow_nonneg (by linarith [one_le_Wt x]) _)
          (Real.rpow_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg x]))) _)
      rw [abs_mul]
      have hE : 0 ≤ (R + enorm4 x) ^ D := Real.rpow_nonneg (by linarith) _
      calc _ ≤ (B₀ * T R) * (K * (R ^ (-3 : ℝ) * (R + enorm4 x) ^ D)) := mul_le_mul (hg R hR x) h4 (abs_nonneg _) (by positivity)
        _ = (B₀ * K) * (T R * R ^ (-3 : ℝ)) * (R + enorm4 x) ^ D := by ring
        _ ≤ _ := by gcongr; simp only [D]; linarith
    · show |(0 : ℝ)| ≤ _; rw [abs_zero]; exact h0
  · show |(0 : ℝ)| ≤ _; rw [abs_zero]; exact h0

/-- **The size of the line `g ℳ_c`.** -/
theorem hs_mcL (hb : 1 ≤ b) (h : McOk b X Mc Fn C Cq A) (hT : ∀ R, 2 ≤ R → 0 ≤ T R) (hgs : ∀ R, 2 ≤ R → ContDiff ℝ ∞ (g R)) (hB : ∀ q, 0 ≤ B q)
    (hg : ∀ R, 2 ≤ R → ∀ q x, enorm4 x ≤ 4 * R → ‖iteratedFDeriv ℝ q (g R) x‖ ≤ B q * T R * R ^ (-(q : ℝ))) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hg' : ∀ R, 2 ≤ R → ∀ x, |g R x| ≤ B₀ * T R) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (mcL b X Mc Fn g) fun R => T R * R ^ (-3 : ℝ) :=
  hs_lead hb (fun R hR => mul_nonneg (hT R hR) (Real.rpow_nonneg (by linarith) _)) (mcF_hsf hb h hT hgs hB hg) (mcF_glob hb h hT hB₀ hg')

end Data

end YMFlow.M3.Proofs.Compare
