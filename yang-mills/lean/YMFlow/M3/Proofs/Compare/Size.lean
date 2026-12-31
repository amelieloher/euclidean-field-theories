module

public import YMFlow.M3.Proofs.Compare.Native
public import YMFlow.Lib.Resolvent.PK4
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.compare: the sizes of the lines (B:508, B:724)

A family of kernels on the joint sites whose coefficients in transport frames are the values of smooth functions with
the bounds of the class `O_a` (`Wt^{a-4+2j-q}` times a power of the logarithm) has the size `R^{a-4}` in the sense of
l.twovertices (`TKer.HasSize`, `hasSize_of_ext`). The lines `sG`, `sN` and the adjoint of `sN` built from a family of
the class `O_a` (l.generator) have the size `R^{a-4}` (`hasSize_sG`, `hasSize_sN`, `hasSize_sNt`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff

variable {N : ℕ}

/-! ## Types of the joint sites -/

theorem sz_type_shift (b : ℕ) (u : Pt ℤ) (s : JSite) : sType b ((jointSiteSites b).shift u s) = sType b s := by
  rcases s with e | x
  · have h := typ_shift (b := b) JSpace.joint u e
    change ((jType b ((jointLinkSites b).shift u e)).1, (jType b ((jointLinkSites b).shift u e)).2.1,
      some (jType b ((jointLinkSites b).shift u e)).2.2) = ((jType b e).1, (jType b e).2.1, some (jType b e).2.2) at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact congrArg Sum.inl (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  · have h := typ_shift (b := b) JSpace.fineP u x
    change ((true, fineType b ((finePtSites b).shift u x), none) : Bool × Pt ℤ × Option Dir) = (true, fineType b x, none) at h
    simp only [Prod.mk.injEq, true_and, and_true] at h
    exact congrArg Sum.inr h

theorem sz_type_eq {b : ℕ} {s s' : JSite} (h : sType b s = sType b s') : ∃ u : Pt ℤ, s = (jointSiteSites b).shift u s' := by
  rcases s with e | x <;> rcases s' with e' | x'
  · have h' : jType b e = jType b e' := Sum.inl_injective h
    obtain ⟨u, hu⟩ := typ_eq (b := b) JSpace.joint (s := e) (s₁ := e') (by
      change ((jType b e).1, (jType b e).2.1, some (jType b e).2.2) = ((jType b e').1, (jType b e').2.1, some (jType b e').2.2)
      rw [h'])
    exact ⟨u, congrArg Sum.inl hu⟩
  · exact absurd h (by simp [sType])
  · exact absurd h (by simp [sType])
  · have h' : fineType b x = fineType b x' := Sum.inr_injective h
    obtain ⟨u, hu⟩ := typ_eq (b := b) JSpace.fineP (s := x) (s₁ := x') (by
      change ((true, fineType b x, none) : Bool × Pt ℤ × Option Dir) = (true, fineType b x', none)
      rw [h'])
    exact ⟨u, congrArg Sum.inr hu⟩

/-! ## Elementary bounds -/

theorem sz_wt_rpow {R : ℝ} (hR : 2 ≤ R) {x : Dir → ℝ} (h1 : R / 4 ≤ enorm4 x) (h2 : enorm4 x ≤ 4 * R) (p : ℝ) :
    Wt x ^ p ≤ 8 ^ |p| * R ^ p := by
  have hlo : R / 8 ≤ Wt x := by
    have := Lib.Poly.enorm4_le x
    simp only [Wt]; linarith [norm_nonneg x]
  have hhi : Wt x ≤ 8 * R := by
    have := Lib.Poly.norm_le_enorm4 x
    simp only [Wt]; linarith
  have hR0 : 0 < R := by linarith
  rcases le_or_gt 0 p with hp | hp
  · calc Wt x ^ p ≤ (8 * R) ^ p := Real.rpow_le_rpow (by linarith) hhi hp
      _ = 8 ^ |p| * R ^ p := by rw [Real.mul_rpow (by norm_num) hR0.le, abs_of_nonneg hp]
  · calc Wt x ^ p ≤ (R / 8) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hp.le
      _ = 8 ^ |p| * R ^ p := by
        rw [Real.div_rpow hR0.le (by norm_num), abs_of_neg hp, Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]

theorem sz_lrw_le {R : ℝ} (hR : 2 ≤ R) {x : Dir → ℝ} (h2 : enorm4 x ≤ 4 * R) (C : ℝ) (hC : 0 ≤ C) :
    LRw R x ^ C ≤ 4 ^ C * (1 + Real.log R) ^ C := by
  have hR0 : 0 < R := by linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hx := Lib.Poly.norm_le_enorm4 x
  have h0 : 0 ≤ LRw R x := add_nonneg hl (Real.log_nonneg (by linarith [norm_nonneg x]))
  have h5 : Real.log (2 + ‖x‖) ≤ Real.log 5 + Real.log R := by
    rw [← Real.log_mul (by norm_num) hR0.ne']
    exact Real.log_le_log (by linarith [norm_nonneg x]) (by linarith)
  have h55 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
  calc LRw R x ^ C ≤ (4 * (1 + Real.log R)) ^ C := Real.rpow_le_rpow h0 (by simp only [LRw]; linarith) hC
    _ = 4 ^ C * (1 + Real.log R) ^ C := Real.mul_rpow (by norm_num) (by linarith)

theorem sz_glob {R : ℝ} (hR : 2 ≤ R) (x : Dir → ℝ) (p : ℝ) {C : ℝ} (hC : 0 ≤ C) (a : ℝ) :
    Wt x ^ p * LRw R x ^ C ≤ R ^ a * (R + enorm4 x) ^ (|p| + C + |a|) := by
  have hR0 : 0 < R := by linarith
  have hx := Lib.Poly.norm_le_enorm4 x
  have he := YMFlow.Lib.Misc.enorm4_nonneg x
  set Y := R + enorm4 x
  have hY : 1 ≤ Y := by linarith
  have hW1 : 1 ≤ Wt x := one_le_Wt x
  have hWY : Wt x ≤ Y := by simp only [Wt]; linarith
  have h1 : Wt x ^ p ≤ Y ^ |p| := by
    rcases le_or_gt 0 p with hp | hp
    · rw [abs_of_nonneg hp]; exact Real.rpow_le_rpow (by linarith) hWY hp
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hW1 hp.le).trans (Real.one_le_rpow hY (abs_nonneg p))
  have hL0 : 0 ≤ LRw R x := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg x]))
  have h2 : LRw R x ^ C ≤ Y ^ C := by
    refine Real.rpow_le_rpow hL0 ?_ hC
    have := Real.log_le_sub_one_of_pos hR0
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + ‖x‖ by linarith [norm_nonneg x])
    simp only [LRw, Y]; linarith
  have h3 : 1 ≤ R ^ a * Y ^ |a| := by
    calc (1 : ℝ) ≤ R ^ (a + |a|) := Real.one_le_rpow (by linarith) (by linarith [neg_abs_le a])
      _ = R ^ a * R ^ |a| := Real.rpow_add hR0 _ _
      _ ≤ R ^ a * Y ^ |a| := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0.le (by linarith) (abs_nonneg a))
          (Real.rpow_nonneg hR0.le _)
  have hY0 : 0 < Y := by linarith
  calc Wt x ^ p * LRw R x ^ C ≤ Y ^ |p| * Y ^ C :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hY0.le _)
    _ ≤ (R ^ a * Y ^ |a|) * (Y ^ |p| * Y ^ C) := le_mul_of_one_le_left (by positivity) h3
    _ = R ^ a * Y ^ (|p| + C + |a|) := by
        rw [Real.rpow_add hY0, Real.rpow_add hY0]; ring

/-! ## Sizes from extensions -/

section Ext

variable {b : ℕ} {X : Lie N} {L : ℝ → TKer N JSite JSite} {a : ℤ}

theorem sz_coef (hb : 0 < b) (hM : ∀ R, 2 ≤ R → (L R).CommMagnetic X (jointSiteSites b) (jointSiteSites b))
    (hC : ∀ R, 2 ≤ R → (L R).CommColourX X) (E : JSite → JSite → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hE : ∀ R, 2 ≤ R → ∀ (j : Fin 3) (s s' r : JSite) α β, sType b s' = sType b r →
      taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
        E s r R j α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (rep : TwoVertices.STyp → JSite) (hrep : ∀ s, sType b (rep (sType b s)) = sType b s) {R : ℝ} (hR : 2 ≤ R)
    (j : Fin 3) (s s' : JSite) (α β : LieIdx N) :
    taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
      E (rep (sType b s)) (rep (sType b s')) R j α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s') := by
  have hS : SOk (jointSiteSites b) := sok_jointSite hb
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, rep (sType b s) = r₀ := ⟨_, rfl⟩
  have hu' := hrep s
  rw [hr₀] at hu' ⊢
  obtain ⟨u, rfl⟩ := sz_type_eq hu'.symm
  have hs' : (jointSiteSites b).shift u ((jointSiteSites b).shift (-u) s') = s' := by
    have := hS.neg (-u) s'; rwa [neg_neg] at this
  have e3 : YMFlow.Lib.Taylor.fc X (jointSiteSites b) (jointSiteSites b) (L R) j ((jointSiteSites b).shift u r₀) s' α β =
      YMFlow.Lib.Taylor.fc X (jointSiteSites b) (jointSiteSites b) (L R) j r₀ ((jointSiteSites b).shift (-u) s') α β := by
    have := fc_shift hS.pos hS.pos (hM R hR) (hC R hR) u r₀ ((jointSiteSites b).shift (-u) s') j
    rw [hs'] at this
    exact congrFun (congrFun this α) β
  have e1 : taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t ((jointSiteSites b).shift u r₀) s' α β) =
      YMFlow.Lib.Taylor.fc X (jointSiteSites b) (jointSiteSites b) (L R) j ((jointSiteSites b).shift u r₀) s' α β := rfl
  have e2 : YMFlow.Lib.Taylor.fc X (jointSiteSites b) (jointSiteSites b) (L R) j r₀ ((jointSiteSites b).shift (-u) s') α β =
      taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t r₀ ((jointSiteSites b).shift (-u) s') α β) :=
    rfl
  rw [e1, e3, e2, hE R hR j _ _ (rep (sType b s')) α β (by rw [sz_type_shift, hrep])]
  congr 1
  have : ptR (-u) = -ptR u := funext fun i => by simp [ptR]
  rw [hS.pos, hS.pos, this]; abel

/-- **Sizes from extensions.** A family whose coefficients in transport frames are the values of smooth functions with
the bounds of the class `O_a` has the size `R^{a-4}`. -/
theorem hasSize_of_ext (hb : 0 < b) (hM : ∀ R, 2 ≤ R → (L R).CommMagnetic X (jointSiteSites b) (jointSiteSites b))
    (hC : ∀ R, 2 ≤ R → (L R).CommColourX X) (E : JSite → JSite → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hE : ∀ R, 2 ≤ R → ∀ (j : Fin 3) (s s' r : JSite) α β, sType b s' = sType b r →
      taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
        E s r R j α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (Kq : Fin 3 → ℕ → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hD : ∀ R, 2 ≤ R → ∀ s r (j : Fin 3) α β, ContDiff ℝ ∞ (E s r R j α β) ∧ ∀ (q : ℕ) v,
      ‖iteratedFDeriv ℝ q (E s r R j α β) v‖ ≤ Kq j q * Wt v ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * LRw R v ^ C) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L fun R => R ^ ((a : ℝ) - 4) := by
  classical
  let rep : TwoVertices.STyp → JSite := fun τ => if h : ∃ s, sType b s = τ then h.choose else Sum.inr 0
  have hrep : ∀ s, sType b (rep (sType b s)) = sType b s := fun s => by
    have h : ∃ s', sType b s' = sType b s := ⟨s, rfl⟩
    simp only [rep, dif_pos h]; exact h.choose_spec
  have hS0 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R ^ ((a : ℝ) - 4) := fun R hR => Real.rpow_nonneg (by linarith) _
  set A : ℝ := |(a : ℝ) - 4| + 4
  set Kt : ℕ → ℝ := fun q => (∑ j : Fin 3, |Kq j q|) * 8 ^ (A + q) * 4 ^ C
  refine ⟨hS0, ⟨fun τ τ' α β R j x => E (rep τ) (rep τ') R j α β x, fun R hR j s s' α β _ _ =>
    sz_coef hb hM hC E hE rep hrep hR j s s' α β, fun τ τ' α β => ⟨hS0, C, Kt, fun R hR j x h1 h2 => ?_⟩⟩, ?_⟩
  · obtain ⟨hd1, hd2⟩ := hD R hR (rep τ) (rep τ') j α β
    refine ⟨hd1.contDiffAt, fun q => (hd2 q x).trans ?_⟩
    have hR0 : 0 < R := by linarith
    set p : ℝ := (a : ℝ) - 4 + 2 * (j : ℕ) - q
    have hjle : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hp : |p| ≤ A + q := by
      have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      simp only [p, A]
      rw [abs_le]; constructor <;> cases abs_cases ((a : ℝ) - 4) <;> linarith
    have hW := sz_wt_rpow hR h1 h2 p
    have hL := sz_lrw_le hR h2 C hC0
    have h8 : (8 : ℝ) ^ |p| ≤ 8 ^ (A + q) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
    have hRp : R ^ p = R ^ ((a : ℝ) - 4) * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1; simp only [p]; push_cast; ring
    have hKq : Kq j q ≤ ∑ j : Fin 3, |Kq j q| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Kq j q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have hLR0 : 0 ≤ LRw R x ^ C := Real.rpow_nonneg (add_nonneg (Real.log_nonneg (by linarith))
      (Real.log_nonneg (by linarith [norm_nonneg x]))) _
    have hW0 : 0 ≤ Wt x ^ p := Real.rpow_nonneg (by linarith [one_le_Wt x]) _
    have hS : 0 ≤ ∑ j : Fin 3, |Kq j q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hlog : 0 ≤ (1 + Real.log R) ^ C := Real.rpow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ R by linarith)]) _
    calc Kq j q * Wt x ^ p * LRw R x ^ C ≤ (∑ j : Fin 3, |Kq j q|) * (8 ^ |p| * R ^ p) * (4 ^ C * (1 + Real.log R) ^ C) :=
          mul_le_mul (mul_le_mul hKq hW hW0 hS) hL hLR0 (mul_nonneg hS (by positivity))
      _ ≤ (∑ j : Fin 3, |Kq j q|) * (8 ^ (A + q) * R ^ p) * (4 ^ C * (1 + Real.log R) ^ C) := by
          gcongr
      _ = Kt q * R ^ ((a : ℝ) - 4) * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ C := by
          rw [hRp]; simp only [Kt]; ring
  · set K0 : ℝ := ∑ j : Fin 3, |Kq j 0|
    refine ⟨max K0 (A + C + |(a : ℝ) - 4|), fun R hR j s s' α β => ?_⟩
    have hR0 : 0 < R := by linarith
    obtain ⟨-, hd2⟩ := hD R hR s s' j α β
    have e := hE R hR j s s' s' α β rfl
    set x := (jointSiteSites b).pos s - (jointSiteSites b).pos s'
    have h0 := hd2 0 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, ← e] at h0
    set p : ℝ := (a : ℝ) - 4 + 2 * (j : ℕ)
    have hjle : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have hp : |p| ≤ A := by
      have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      simp only [p, A]
      rw [abs_le]; constructor <;> cases abs_cases ((a : ℝ) - 4) <;> linarith
    have hg := sz_glob hR x p hC0 ((a : ℝ) - 4)
    have hKq : Kq j 0 ≤ K0 :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Kq j 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have hY : 1 ≤ R + enorm4 x := by linarith [YMFlow.Lib.Misc.enorm4_nonneg x]
    have hL0 : 0 ≤ Wt x ^ p * LRw R x ^ C := mul_nonneg (Real.rpow_nonneg (by linarith [one_le_Wt x]) _)
      (Real.rpow_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg x]))) _)
    have hK0 : 0 ≤ K0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : (R + enorm4 x) ^ (|p| + C + |(a : ℝ) - 4|) ≤ (R + enorm4 x) ^ (max K0 (A + C + |(a : ℝ) - 4|)) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith [le_max_right K0 (A + C + |(a : ℝ) - 4|)])
    have hRa : 0 ≤ R ^ ((a : ℝ) - 4) := Real.rpow_nonneg hR0.le _
    calc |taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β)|
        ≤ Kq j 0 * Wt x ^ p * LRw R x ^ C := h0
      _ ≤ K0 * (Wt x ^ p * LRw R x ^ C) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hKq hL0
      _ ≤ max K0 (A + C + |(a : ℝ) - 4|) * (R ^ ((a : ℝ) - 4) * (R + enorm4 x) ^ (max K0 (A + C + |(a : ℝ) - 4|))) :=
          mul_le_mul (le_max_left _ _) (hg.trans (mul_le_mul_of_nonneg_left hpow hRa)) hL0
            (hK0.trans (le_max_left _ _))
      _ = _ := by ring

end Ext

/-! ## The lines of the graphs -/

section Lines

variable {b : ℕ} {X : Lie N}

theorem sz_frame_zero {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} {s : S} {s' : S'}
    (h : ∀ n, F n s s' = 0) (j : ℕ) (α β : LieIdx N) : taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) = 0 := by
  have e : (fun t => F.frame X dS dS' t s s' α β) = fun _ => 0 := funext fun t => by
    simp only [TKer.frame, TKer.eval, h, smul_zero, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_apply]
  rw [e]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun j

theorem sz_cc_sblk {A : TKer N JLink JLink} {B : TKer N JLink (Pt ℤ)} {C : TKer N (Pt ℤ) JLink} (hA : A.CommColourX X)
    (hB : B.CommColourX X) (hC : C.CommColourX X) : (sblk A B C).CommColourX X := by
  intro n s s'
  rcases s with s | s <;> rcases s' with s' | s'
  · exact hA n s s'
  · exact hB n s s'
  · exact hC n s s'
  · show adMat X * 0 = 0 * adMat X
    rw [Matrix.mul_zero, Matrix.zero_mul]

theorem sz_cc_zero {S S' : Type} : (0 : TKer N S S').CommColourX X := fun n s s' => by
  show adMat X * 0 = 0 * adMat X
  rw [Matrix.mul_zero, Matrix.zero_mul]

theorem sz_zero_bd {R C : ℝ} (hR : 2 ≤ R) {K : ℝ} (hK : 0 ≤ K) (p : ℝ) (q : ℕ) (v : Dir → ℝ) :
    ‖iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) v‖ ≤ K * Wt v ^ p * LRw R v ^ C := by
  have h0 : (fun _ : Dir → ℝ => (0 : ℝ)) = 0 := rfl
  rw [h0, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  have := one_le_Wt v
  have : 0 ≤ LRw R v := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith [norm_nonneg v]))
  positivity

/-- **The line `sG G` of a family of the class `O_a`** has the size `R^{a-4}`. -/
theorem hasSize_sG (hb : 0 < b) {a : ℤ} {G : ℝ → TKer N JLink JLink}
    (hG : IsClassO X (JSpace.joint.sites b) (JSpace.joint.sites b) (JSpace.joint.typ b) (JSpace.joint.typ b) a G) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (fun R => sG (G R))
      fun R => R ^ ((a : ℝ) - 4) := by
  obtain ⟨C, Cq, Fn, hC1, hCq, hd⟩ := isClassO_data hG
  obtain ⟨A, hA0, hA⟩ := chi_bound
  have hb1 : 1 ≤ b := hb
  let E : JSite → JSite → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ := fun s r R j α β =>
    Sum.elim (fun e => Sum.elim (fun r => extG X b .joint .joint G Fn R j e r α β) (fun _ _ => 0) r) (fun _ _ => 0) s
  refine hasSize_of_ext hb (fun R hR => commMagnetic_sblk (hG.1 R hR).1 sz_cm_zero sz_cm_zero)
    (fun R hR => sz_cc_sblk (hG.1 R hR).2 sz_cc_zero sz_cc_zero) E ?_
    (fun j q => extK A Cq ((a : ℝ) - 4 + 2 * (j : ℕ)) C C q) (by linarith) ?_
  · intro R hR j s s' r α β hs
    rcases s with e | x <;> rcases s' with e' | x' <;> rcases r with r | r
    · have h' : jType b e' = jType b r := Sum.inl_injective hs
      have h2 : JSpace.joint.typ b e' = JSpace.joint.typ b r := by
        change ((jType b e').1, (jType b e').2.1, some (jType b e').2.2) = ((jType b r).1, (jType b r).2.1, some (jType b r).2.2)
        rw [h']
      exact (extG_spec X hb1 .joint .joint a G hC1 hCq hd hA0 hA hR).2 j e e' r h2 α β
    · exact absurd hs (by simp [sType])
    · exact absurd hs (by simp [sType])
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
  · intro R hR s r j α β
    have hK : 0 ≤ extK A Cq ((a : ℝ) - 4 + 2 * (j : ℕ)) C C 0 := extK_nonneg hA0 hCq _ (by linarith) 0
    rcases s with e | x
    · rcases r with r | r
      · exact (extG_spec X hb1 .joint .joint a G hC1 hCq hd hA0 hA hR).1 j e r α β
      · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩
    · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩

/-- **The line `sN N` of a family of the class `O_a`** has the size `R^{a-4}`. -/
theorem hasSize_sN (hb : 0 < b) {a : ℤ} {Nk : ℝ → TKer N (Pt ℤ) JLink}
    (hN : IsClassO X (JSpace.fineP.sites b) (JSpace.joint.sites b) (JSpace.fineP.typ b) (JSpace.joint.typ b) a Nk) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (fun R => sN (Nk R))
      fun R => R ^ ((a : ℝ) - 4) := by
  obtain ⟨C, Cq, Fn, hC1, hCq, hd⟩ := isClassO_data hN
  obtain ⟨A, hA0, hA⟩ := chi_bound
  have hb1 : 1 ≤ b := hb
  let E : JSite → JSite → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ := fun s r R j α β =>
    Sum.elim (fun _ _ => 0) (fun x => Sum.elim (fun r => extG X b .fineP .joint Nk Fn R j x r α β) (fun _ _ => 0) r) s
  refine hasSize_of_ext hb (fun R hR => commMagnetic_sblk sz_cm_zero sz_cm_zero (hN.1 R hR).1)
    (fun R hR => sz_cc_sblk sz_cc_zero sz_cc_zero (hN.1 R hR).2) E ?_
    (fun j q => extK A Cq ((a : ℝ) - 4 + 2 * (j : ℕ)) C C q) (by linarith) ?_
  · intro R hR j s s' r α β hs
    rcases s with e | x <;> rcases s' with e' | x' <;> rcases r with r | r
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · have h' : jType b e' = jType b r := Sum.inl_injective hs
      have h2 : JSpace.joint.typ b e' = JSpace.joint.typ b r := by
        change ((jType b e').1, (jType b e').2.1, some (jType b e').2.2) = ((jType b r).1, (jType b r).2.1, some (jType b r).2.2)
        rw [h']
      exact (extG_spec X hb1 .fineP .joint a Nk hC1 hCq hd hA0 hA hR).2 j x e' r h2 α β
    · exact absurd hs (by simp [sType])
    · exact absurd hs (by simp [sType])
    · exact sz_frame_zero (fun _ => rfl) j α β
  · intro R hR s r j α β
    rcases s with e | x
    · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩
    · rcases r with r | r
      · exact (extG_spec X hb1 .fineP .joint a Nk hC1 hCq hd hA0 hA hR).1 j x r α β
      · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩

theorem sN_adj (Nk : TKer N (Pt ℤ) JLink) : (sN Nk).adj = sblk 0 Nk.adj 0 := by
  funext n x y
  rcases x with x | x <;> rcases y with y | y <;> simp [sN, sblk, TKer.adj]

/-- **The adjoint of the line `sN N`** has the size `R^{a-4}`. -/
theorem hasSize_sNt (hb : 0 < b) {a : ℤ} {Nk : ℝ → TKer N (Pt ℤ) JLink}
    (hN : IsClassO X (JSpace.fineP.sites b) (JSpace.joint.sites b) (JSpace.fineP.typ b) (JSpace.joint.typ b) a Nk) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (fun R => (sN (Nk R)).adj)
      fun R => R ^ ((a : ℝ) - 4) := by
  have hN' := isClassO_adj (sok_finePts hb).pos (sok_jointLink hb).pos hN
  obtain ⟨C, Cq, Fn, hC1, hCq, hd⟩ := isClassO_data hN'
  obtain ⟨A, hA0, hA⟩ := chi_bound
  have hb1 : 1 ≤ b := hb
  simp only [sN_adj]
  let E : JSite → JSite → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ := fun s r R j α β =>
    Sum.elim (fun e => Sum.elim (fun _ _ => 0) (fun r => extG X b .joint .fineP (fun R => (Nk R).adj) Fn R j e r α β) r)
      (fun _ _ => 0) s
  refine hasSize_of_ext hb (fun R hR => commMagnetic_sblk sz_cm_zero (hN'.1 R hR).1 sz_cm_zero)
    (fun R hR => sz_cc_sblk sz_cc_zero (hN'.1 R hR).2 sz_cc_zero) E ?_
    (fun j q => extK A Cq ((a : ℝ) - 4 + 2 * (j : ℕ)) C C q) (by linarith) ?_
  · intro R hR j s s' r α β hs
    rcases s with e | x <;> rcases s' with e' | x' <;> rcases r with r | r
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact absurd hs (by simp [sType])
    · exact absurd hs (by simp [sType])
    · have h' : fineType b x' = fineType b r := Sum.inr_injective hs
      have h2 : JSpace.fineP.typ b x' = JSpace.fineP.typ b r := by
        change ((true, fineType b x', none) : Bool × Pt ℤ × Option Dir) = (true, fineType b r, none)
        rw [h']
      exact (extG_spec X hb1 .joint .fineP a (fun R => (Nk R).adj) hC1 hCq hd hA0 hA hR).2 j e x' r h2 α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
  · intro R hR s r j α β
    rcases s with e | x
    · rcases r with r | r
      · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩
      · exact (extG_spec X hb1 .joint .fineP a (fun R => (Nk R).adj) hC1 hCq hd hA0 hA hR).1 j e r α β
    · exact ⟨contDiff_const, fun q v => sz_zero_bd hR (extK_nonneg hA0 hCq _ (by linarith) q) _ q v⟩

end Lines

end YMFlow.M3.Proofs.Compare
