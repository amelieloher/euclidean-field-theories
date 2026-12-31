module

public import YMFlow.M3.Proofs.Annulus.Region

/-!
# l.annulus, helper: the atoms of the lines (B:976-978)

On the annuli `OA a b R = {aR < |z| < bR}` (`0 < a`): the continuum lines (`Lines`: `[tʲ]L_R(z) = R^{-m+2j}ℓ_j(z/R)`)
have `BdR (OA a b) (-m + 2j) 0`; the remainders of l.kernels (i) (`IsFundSolBound a' j`) have `BdR (OA a b) (a' + 2j) 1`
(`a ≥ 1/32`); functions with global bounds `C_q R^{e-q}` (l.insert) have `BdR (OA a b) e 0`. Lifted to the region of a
line `OL R` (separation, displacement) by `fst`, `snd`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

namespace BdR

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : ℝ → Set E} {f : ℝ → E → ℝ}

/-- From pointwise bounds of each order. -/
lemma of_bounds (e : ℤ) (k : ℕ) (hO : ∀ R, 32 ≤ R → IsOpen (O R))
    (hcd : ∀ R, 32 ≤ R → ContDiffOn ℝ 3 (f R) (O R))
    (hb : ∀ q : ℕ, q ≤ 3 → ∃ C : ℝ, ∀ R, 32 ≤ R → ∀ p ∈ O R,
      ‖iteratedFDeriv ℝ q (f R) p‖ ≤ C * (R ^ e * Real.log R ^ k) * R⁻¹ ^ q) : BdR O e k f := by
  choose! C hC using hb
  refine ⟨max (max (C 0) (C 1)) (max (C 2) (C 3)) ⊔ 0, le_sup_right, fun R hR =>
    ⟨hO R hR, mul_nonneg le_sup_right (rk_nonneg hR e k), hcd R hR, fun p hp q hq => ?_⟩⟩
  refine (hC q hq R hR p hp).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (rk_nonneg hR e k)) (pow_nonneg (inv_nonneg' hR) q))
  refine le_trans ?_ le_sup_left
  interval_cases q <;> simp

end BdR

/-- The open annulus `aR < |z| < bR`. -/
def OA (a b R : ℝ) : Set (Dir → ℝ) := {z | a * R < enorm4 z ∧ enorm4 z < b * R}

lemma isOpen_OA (a b R : ℝ) : IsOpen (OA a b R) :=
  (isOpen_lt continuous_const YMFlow.Lib.Misc.continuous_enorm4).inter
    (isOpen_lt YMFlow.Lib.Misc.continuous_enorm4 continuous_const)

lemma OL_eq (R : ℝ) : OL R = Prod.fst ⁻¹' OA (1 / 9) 9 R ∩ Prod.snd ⁻¹' OA (1 / 23) 10 R := by
  ext w; simp only [OL, OA, mem_inter_iff, mem_preimage, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h4⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, h2, by linarith, h4⟩

namespace BdR

variable {e : ℤ} {k : ℕ}

/-- A function of the displacement. -/
lemma snd {a b : ℝ} {F : ℝ → (Dir → ℝ) → ℝ} (hF : BdR (OA a b) e k F)
    (hab : a = 1 / 23 ∧ b = 10) : BdR OL e k (fun R w => F R w.2) := by
  obtain ⟨rfl, rfl⟩ := hab
  have := hF.comp (ContinuousLinearMap.snd ℝ (Dir → ℝ) (Dir → ℝ)) le_rfl (ContinuousLinearMap.norm_snd_le _ _ _)
  exact this.mono_set (fun R _ => isOpen_OL R) fun R _ w hw => by rw [OL_eq] at hw; exact hw.2

/-- **Scaling on an annulus**: `z ↦ R^e ℓ(z/R)`, `ℓ` smooth off `0`. -/
lemma annulus_scale {ℓ : (Dir → ℝ) → ℝ} (hℓ : ∀ w, w ≠ 0 → ContDiffAt ℝ 3 ℓ w) {a b : ℝ} (ha : 0 < a)
    {F : ℝ → (Dir → ℝ) → ℝ} (hF : ∀ R, 32 ≤ R → ∀ z ∈ OA a b R, R ^ e * ℓ (R⁻¹ • z) = F R z) :
    BdR (OA a b) e 0 F := by
  refine of_scale (O₁ := {w | w ≠ 0}) isOpen_ne (fun w hw => (hℓ w hw).contDiffWithinAt)
    (isCompact_annulus a b) (fun w hw => ne_zero_of_enorm4 (ha.trans_le hw.1)) (isOpen_OA a b 1)
    (fun w hw => ⟨by simpa using hw.1.le, by simpa using hw.2.le⟩) e (fun R _ => isOpen_OA a b R)
    (fun R hR z hz => ?_) hF
  have hR0 : 0 < R := by linarith
  obtain ⟨h1, h2⟩ := hz
  simp only [OA, mem_setOf_eq, mul_one]
  rw [enorm4_smul, abs_of_pos (inv_pos.2 hR0), inv_mul_eq_div]
  exact ⟨by rw [lt_div_iff₀ hR0]; exact h1, by rw [div_lt_iff₀ hR0]; exact h2⟩

/-- **A continuum line** (scaling `L_R(Rw) = R^{-m}L_1(R²t, w)`): `[tʲ]` has `BdR (OA a b) (-m + 2j) 0`. -/
lemma line {L : ℝ → ℝ → (Dir → ℝ) → ℝ} {m : ℕ}
    (hs : ∀ t R w, 0 < R → w ≠ 0 → L t R (R • w) = (R ^ m)⁻¹ * L (R ^ 2 * t) 1 w)
    (hsm : ∀ t w, w ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × (Dir → ℝ) => L p.1 1 p.2) (t, w)) {a b : ℝ} (ha : 0 < a)
    (j : ℕ) : BdR (OA a b) (-(m : ℤ) + 2 * (j : ℤ)) 0 (fun R z => taylorCoeff j (fun t => L t R z)) := by
  set ℓ : (Dir → ℝ) → ℝ := fun w => taylorCoeff j (fun t => L t 1 w)
  have hℓ : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ ℓ w := fun w hw =>
    tc_cda (U := {w | w ≠ 0}) (Φ := fun p => L p.1 1 p.2) (fun t w hw => hsm t w hw) j hw
  refine annulus_scale (fun w hw => (hℓ w hw).of_le (WithTop.coe_le_coe.2 le_top)) ha fun R hR z hz => ?_
  have hR0 : 0 < R := by linarith
  have hz0 : z ≠ 0 := ne_zero_of_enorm4 ((mul_pos ha hR0).trans hz.1)
  obtain ⟨w, rfl⟩ : ∃ w, z = R • w := ⟨R⁻¹ • z, by rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]⟩
  have hw : w ≠ 0 := by rintro rfl; exact hz0 (smul_zero R)
  rw [smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  simp only [hs _ R w hR0 hw, ℓ]
  rw [YMFlow.Lib.Taylor.taylorCoeff_const_mul, YMFlow.Lib.Taylor.taylorCoeff_comp_mul (R ^ 2) (fun t => L t 1 w) j,
    ← mul_assoc, zpow_add₀ hR0.ne', zpow_neg, zpow_natCast, zpow_mul, zpow_natCast, zpow_ofNat]

/-- The entries of a matrix line (`Lines.scaleBd_of`). -/
lemma lineM {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N} {m : ℕ}
    (hs : ∀ t R w, 0 < R → w ≠ 0 → L t R (R • w) = (R ^ m)⁻¹ • L (R ^ 2 * t) 1 w)
    (hsm : ∀ p : P3, p.2.2 ≠ 0 → SmE (fun q : P3 => L q.1 1 q.2.2) p) {a b : ℝ} (ha : 0 < a) (j : ℕ)
    (α β : LieIdx N) :
    BdR (OA a b) (-(m : ℤ) + 2 * (j : ℤ)) 0 (fun R z => taylorCoeff j (fun t => L t R z α β)) :=
  line (L := fun t R y => L t R y α β) (m := m)
    (fun t R w hR hw => by simp only [hs t R w hR hw, Matrix.smul_apply, smul_eq_mul]) (sm_at hsm α β) ha j

/-- **The remainders of l.kernels (i)** on annuli `aR < |z| < bR` with `32a ≥ 1`. -/
lemma fund {a' : ℤ} {j : ℕ} {F : (Dir → ℝ) → ℝ} (hF : IsFundSolBound a' j F) {a b : ℝ} (ha : 1 ≤ 32 * a) :
    BdR (OA a b) (a' + 2 * (j : ℤ)) 1 (fun _ => F) := by
  have ha0 : 0 < a := by linarith
  refine of_bounds _ _ (fun R _ => isOpen_OA a b R)
    (fun R _ => (hF.1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn) fun q _ => ?_
  obtain ⟨C, hC0, hC⟩ := fundBound_annulus hF ha0 b q
  refine ⟨C, fun R hR z hz => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : 1 ≤ enorm4 z := by nlinarith [hz.1]
  refine (hC R (by linarith) z hz.1.le hz.2.le h1).trans (le_of_eq ?_)
  rw [Real.rpow_sub hR0, Real.rpow_add hR0, Real.rpow_intCast, Real.rpow_natCast, inv_pow,
    show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, zpow_add₀ hR0.ne',
    zpow_mul, zpow_natCast, zpow_ofNat, pow_one]
  rw [show (R ^ 2) ^ j = R ^ (2 * j) by rw [pow_mul]]
  field_simp

/-- **Global bounds** `‖DᵠF_R‖ ≤ C_q R^{e-q}`. -/
lemma global {F : ℝ → (Dir → ℝ) → ℝ} (hcd : ∀ R, 32 ≤ R → ContDiff ℝ 3 (F R)) {Cd : ℕ → ℝ}
    (hb : ∀ (q : ℕ) (R : ℝ), 32 ≤ R → ∀ z, ‖iteratedFDeriv ℝ q (F R) z‖ ≤ Cd q * R ^ ((e : ℝ) - q)) (a b : ℝ) :
    BdR (OA a b) e 0 F := by
  refine of_bounds _ _ (fun R _ => isOpen_OA a b R) (fun R hR => (hcd R hR).contDiffOn) fun q _ =>
    ⟨Cd q, fun R hR z _ => (hb q R hR z).trans (le_of_eq ?_)⟩
  have hR0 : 0 < R := by linarith
  rw [Real.rpow_sub hR0, Real.rpow_intCast, Real.rpow_natCast, inv_pow, pow_zero, mul_one]
  field_simp

end BdR

end YMFlow.M3.Proofs.Annulus
