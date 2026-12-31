module

public import SigmaModel.Proofs.Del.ChildInsertionPath.Moving

/-!
# The inserted field and the family of exact profiles, P2:L4024–4041

The output with the fine insertion is close to an exact profile at scale `s` about the child face.
The profile then moves to scale `L s` about the parent corner, where it is close to the output
with the coarse insertion.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

/-- The fields joining the two insertions: `T` is the fine one, `X'` the coarse one. -/
structure Family (c : Consts) (s : ℝ) (g : Grid) (U : Config g.X 3 → ℝ) (p : g.Y) (b : Sph 3)
    (X T X' : Config g.X 3) (Z : ℝ → Config g.X 3) : Prop where
  flat : ∃ q, Tame c s g p X q ∧ ∀ x, Near (refineCorner g p) (radO c s) x → q x = b
  tameT : Tame c s g p X T
  tameX' : Tame c s g p X X'
  tame : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tame c s g p X (Z t)
  start : ∀ x, ‖(Z 0 x : Amb 3) - T x‖ ≤ c.k3 / s ^ 3
  finish : ∀ x, ‖(X' x : Amb 3) - Z 1 x‖ ≤ c.k2 / s
  chordT : ∀ e : Bond g.fine, Near (refineCorner g p) (radB c s) e.1 →
    Near (refineCorner g p) (radB c s) e.tip → chord T e ≤ c.kp / s + 2 * (c.k3 / s ^ 3)
  chordZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Bond g.fine,
    Near (refineCorner g p) (radB c s) e.1 → Near (refineCorner g p) (radB c s) e.tip →
    chord (Z t) e ≤ c.kp / s
  speed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
    ‖(Z t x : Amb 3) - Z u x‖ ≤ c.arc / 2 * |t - u|
  exact : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w, Exact c s g U p b (Z t) w

/-- The phase at a nearby base is followed by a phase at `b`, with a displacement of the
profile bounded by the displacement of the base, P2:L4027. -/
private theorem exists_child_phase {ψ : ℝ → ℝ} {D A : ℝ} {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ D A) (b0 b : Sph 3)
    (h : ‖(b0 : Amb 3) - b‖ ≤ 1) (v : Sph 2) :
    ∃ v' : Sph 2, ∀ sign z, ‖wvec ψ D frame b0 v sign z - wvec ψ D frame b v' sign z‖ ≤
      4 * ‖(b0 : Amb 3) - b‖ := by
  have hinner : -1 < inner ℝ (b0 : Amb 3) (b : Amb 3) := by
    have h1 := norm_sub_sq_real (b0 : Amb 3) (b : Amb 3)
    rw [norm_eq_of_mem_sphere b0, norm_eq_of_mem_sphere b] at h1
    have h2 : ‖(b0 : Amb 3) - b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    nlinarith
  obtain ⟨hRn, hRb, -, hRd, -⟩ := Bg.ShortestRotation.proof 3 b0 b hinner
  set R := Bg.shortestRotation (b0 : Amb 3) (b : Amb 3) with hR
  set a0 := frameVector frame b0 v with ha0
  have ha0n : ‖a0‖ = 1 := norm_frameVector hf _ _
  have ha1n : ‖R a0‖ = 1 := (hRn _).trans ha0n
  have ha1b : inner ℝ (b : Amb 3) (R a0) = 0 := by
    let I : Amb 3 →ₗᵢ[ℝ] Amb 3 := ⟨R.toLinearMap, hRn⟩
    have h1 : inner ℝ (R (b0 : Amb 3)) (R a0) = inner ℝ (b0 : Amb 3) a0 := I.inner_map_map _ _
    rw [hRb] at h1
    rw [h1]
    exact inner_frameVector hf _ _
  have ha01 : ‖a0 - R a0‖ ≤ ‖(b0 : Amb 3) - b‖ := by
    have h1 := (R - ContinuousLinearMap.id ℝ (Amb 3)).le_opNorm a0
    rw [hRd, ha0n, mul_one, sub_apply, ContinuousLinearMap.id_apply, norm_sub_rev,
      Subtype.dist_eq, dist_eq_norm] at h1
    exact h1
  obtain ⟨v', hv'⟩ := exists_phase hf b (R a0) ha1n ha1b
  refine ⟨v', fun sign z => ?_⟩
  have h2 := norm_frameMap_change (b := (b0 : Amb 3)) (b' := (b : Amb 3)) (a := a0)
    (a' := R a0) (norm_eq_of_mem_sphere b) ha0n sign (hψ.unit z)
  rw [wvec_eq, wvec_eq, ← ha0, hv']
  linarith

section

variable {c : Consts} {s : ℝ} {g : Grid} {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3}
  {U : Config g.X 3 → ℝ} {K : Matrix g.X g.X ℝ} {Sstar : Config g.Y 3 → Config g.X 3}
  {p : g.Y} {V V' : Config g.Y 3} {coarsePhase : Sph 2} {sign : Fin 2} {X X' : Config g.X 3}
  (hc : c.Good) (hL : Large c s) (hd : Data c s g φ ψ frame U K Sstar)
  (hF : Faces c s g ψ frame Sstar p V V' coarsePhase sign X X')
  (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ c.D c.A)

include hc hL

/-- The chords inside the flattened square are small compared with `1/s`. -/
private theorem k1_small : c.k1 / s ^ 3 ≤ 1 / s ∧ c.k1 / s ^ 3 ≤ 1 := by
  have hs := scale_pos hc hL
  have h1 := (k_facts hc).2.2.1
  have h2 : c.k1 ≤ s := by
    have h3 := hL.big
    have h4 := hc.D
    unfold Consts.k3 at h3
    linarith
  have h5 : 1 ≤ s := by linarith [hL.hundred]
  have h6 : c.k1 / s ^ 3 ≤ 1 / s := by
    rw [div_le_div_iff₀ (by positivity) hs, one_mul]
    have h7 : c.k1 * s ≤ s * s := mul_le_mul_of_nonneg_right h2 hs.le
    have h8 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ h5 (by norm_num)
    nlinarith
  exact ⟨h6, h6.trans ((div_le_one hs).mpr h5)⟩

private theorem k3_small : 10 * (c.k3 / s ^ 3) ≤ 1 / s := by
  have hs := scale_pos hc hL
  have h1 : 10 * c.k3 ≤ s := by
    have := hL.big
    have := hc.D
    linarith
  have h2 : 1 ≤ s := by linarith [hL.hundred]
  have h3 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

private theorem kp_le : c.kp / s ≤ c.kc / s :=
  div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.1 (scale_pos hc hL).le

include hd hF

/-- The first output with the flattened square set to the coarse base. -/
private theorem exists_flat :
    ∃ q, Tame c s g p X q ∧
      ∀ x, Near (refineCorner g p) (radO c s) x → q x = V (baseSite c.D s p) := by
  classical
  have hs := scale_pos hc hL
  set b := V (baseSite c.D s p) with hb
  set q : Config g.X 3 := fun x => if Near (refineCorner g p) (radO c s) x then b else X x
    with hq
  have qin (x : g.X) (hx : Near (refineCorner g p) (radO c s) x) : q x = b := by
    simp only [hq, ite_eq_left hx]
  have qout (x : g.X) (hx : ¬ Near (refineCorner g p) (radO c s) x) : q x = X x := by
    simp only [hq, ite_eq_right hx]
  refine ⟨q, ⟨qout, fun e h1 h2 => ?_⟩, qin⟩
  have hXb (x : g.X) (hx : Near (refineCorner g p) (radB c s) x) :
      ‖(X x : Amb 3) - b‖ ≤ c.kc / s :=
    (X_base hc hL hd hF x hx).trans ((k1_small hc hL).1.trans
      (div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.2 hs.le))
  have h0 : 0 ≤ c.kc / s := div_nonneg (by linarith [(k_facts hc).2.2.2.2.2.2.2]) hs.le
  unfold chord
  by_cases o1 : Near (refineCorner g p) (radO c s) e.1 <;>
    by_cases o2 : Near (refineCorner g p) (radO c s) e.tip
  · rw [qin _ o1, qin _ o2, sub_self, norm_zero]
    exact h0
  · rw [qin _ o1, qout _ o2, norm_sub_rev]
    exact hXb _ h2
  · rw [qout _ o1, qin _ o2]
    exact hXb _ h1
  · rw [qout _ o1, qout _ o2]
    exact (X_chord hc hL hd hF e h1 h2).le.trans ((pow_facts hc hL).1.trans
      (div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.2 hs.le))

include hψ

/-- The chords of the moving profile, P2:L4035. -/
private theorem moving_chord (hf : Del.IsFrame frame) {v : Sph 2} {a : ℤ × ℤ}
    (ha : a.1.natAbs ≤ c.L ∧ a.2.natAbs ≤ c.L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (z : Config g.X 3)
    (zin : ∀ x, Near (refineCorner g p) (radO c s) x → (z x : Amb 3) =
      wvec ψ c.D frame (V (baseSite c.D s p)) v sign
        (movePoint c s (refineCorner g p) x a t))
    (zout : ∀ x, ¬ Near (refineCorner g p) (radO c s) x → z x = X x)
    (e : Bond g.fine) (h1 : Near (refineCorner g p) (radB c s) e.1)
    (h2 : Near (refineCorner g p) (radB c s) e.tip) : chord z e ≤ c.kp / s := by
  have hs := scale_pos hc hL
  have hA := hc.A
  have hAO := radA_succ_le hc hL
  have hOB := radO_succ_le hc hL
  have hRB := radB_lt hc hL hd
  set c0 := refineCorner g p with hc0
  set b := V (baseSite c.D s p) with hb
  have hkp : 1 / s ≤ c.kp / s :=
    div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.1 hs.le
  have mixed (x y : g.X) (hx : Near c0 (radO c s) x) (hxA : ¬ Near c0 (radA c s) x)
      (hy : ¬ Near c0 (radO c s) y) (hyB : Near c0 (radB c s) y) :
      ‖(z x : Amb 3) - z y‖ ≤ c.kp / s := by
    have e1 : (z x : Amb 3) = b := by
      rw [zin x hx]
      exact wvec_pole hψ _ _ _ (movePoint_far hc hL ha ht hxA)
    rw [e1, zout y hy, norm_sub_rev]
    exact (X_base hc hL hd hF y hyB).trans ((k1_small hc hL).1.trans hkp)
  unfold chord
  by_cases o1 : Near c0 (radO c s) e.1 <;> by_cases o2 : Near c0 (radO c s) e.tip
  · rw [zin _ o1, zin _ o2]
    refine (norm_wvec_sub hf hψ _ _ _ _ _).trans ?_
    rw [norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left
      (movePoint_bond hc hL ht e o1 (by omega)) hA.le).trans ?_
    rw [mul_one_div]
    unfold Consts.kp
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  · refine mixed _ _ o1 (fun h => o2 ?_) o2 h2
    exact near_mono (near_trans h (near_tip e)) hAO
  · rw [norm_sub_rev]
    refine mixed _ _ o2 (fun h => o1 ?_) o1 h1
    exact near_mono (near_trans h (near_symm (near_tip e))) hAO
  · rw [zout _ o1, zout _ o2]
    exact (X_chord hc hL hd hF e h1 h2).le.trans ((pow_facts hc hL).1.trans hkp)

include hf

/-- The fields of the path between the fine and the coarse insertion. -/
theorem exists_family (p' : g.X) (hp' : p' ∈ g.block p) (finePhase : Sph 2) :
    ∃ Z, Family c s g U p (V (baseSite c.D s p)) X
      (insertionMap ψ (c.D * s) s frame p' (baseSite c.D s p') finePhase sign X) X' Z := by
  classical
  have hs := scale_pos hc hL
  have hd100 := d_large hc hL
  have hLd := Ld_large hc hL
  obtain ⟨hL10, hL100⟩ := side_facts hc hL
  set T := insertionMap ψ (c.D * s) s frame p' (baseSite c.D s p') finePhase sign X with hT
  set b := V (baseSite c.D s p) with hb
  set c0 := refineCorner g p with hc0
  have hp'c : Near c0 c.L p' := by
    rw [← hd.side]
    exact near_of_mem_block hd.legal p hp'
  have hOB := radO_succ_le hc hL
  obtain ⟨hOlo, -⟩ := radO_bounds hc hL
  obtain ⟨hBlo, -⟩ := radB_bounds hc hL
  have hRB := radB_lt hc hL hd
  have hLB : c.L + c.L + 2 ≤ radB c s := by
    have key : ((c.L + c.L + 2 : ℕ) : ℝ) ≤ radB c s := by
      push_cast
      linarith
    exact_mod_cast key
  -- the base of the child
  set base' := baseSite c.D s p' with hbase'
  have hbase : Near c0 (radB c s) base' := by
    have h1 : Near p' (Nat.ceil (4 * (c.D * s))) base' :=
      near_base hc hL p' (Nat.le_ceil _)
    refine near_mono (near_trans hp'c h1) ?_
    have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (c.D * s) by linarith)
    have key : ((c.L + Nat.ceil (4 * (c.D * s)) : ℕ) : ℝ) ≤ radB c s := by
      push_cast
      linarith
    exact_mod_cast key
  set b0 := X base' with hb0
  have hXb (x : g.X) (hx : Near c0 (radB c s) x) : ‖(X x : Amb 3) - b‖ ≤ c.k1 / s ^ 3 :=
    X_base hc hL hd hF x hx
  have hbb : ‖(b0 : Amb 3) - b‖ ≤ c.k1 / s ^ 3 := hXb _ hbase
  obtain ⟨phase', hphase⟩ :=
    exists_child_phase hf hψ b0 b (hbb.trans (k1_small hc hL).2) finePhase
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_phase_arc phase' coarsePhase
  set a := offs c0 p' with ha
  have haL : a.1.natAbs ≤ c.L ∧ a.2.natAbs ≤ c.L := hp'c
  set Z : ℝ → Config g.X 3 := fun t x =>
    if Near c0 (radO c s) x then
      ⟨wvec ψ c.D frame b (γ t) sign (movePoint c s c0 x a t),
        mem_sphere_zero_iff_norm.mpr (norm_wvec hf hψ _ _ _ _)⟩
    else X x with hZ
  have Zin (t : ℝ) (x : g.X) (hx : Near c0 (radO c s) x) :
      (Z t x : Amb 3) = wvec ψ c.D frame b (γ t) sign (movePoint c s c0 x a t) := by
    simp only [hZ, ite_eq_left hx]
  have Zout (t : ℝ) (x : g.X) (hx : ¬ Near c0 (radO c s) x) : Z t x = X x := by
    simp only [hZ, ite_eq_right hx]
  have Zchord (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : Bond g.fine)
      (h1 : Near c0 (radB c s) e.1) (h2 : Near c0 (radB c s) e.tip) :
      chord (Z t) e ≤ c.kp / s :=
    moving_chord hc hL hd hF hψ hf haL ht (Z t) (Zin t) (Zout t) e h1 h2
  -- the fine insertion
  have hToff (x : g.X) (hx : ¬ Near c0 (radO c s) x) : T x = X x := by
    refine insertion_far hf hψ hs _ _ _ _ _ _ ?_
    by_contra hlt
    rw [not_le] at hlt
    have h1 : Near p' (Nat.ceil (2 * (c.D * s) + 1)) x := by
      refine near_of_norm_faceOffset (r := 2 * (c.D * s)) (by linarith) ?_
      have := Nat.le_ceil (2 * (c.D * s) + 1)
      linarith
    refine hx (near_mono (near_trans hp'c h1) ?_)
    have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (c.D * s) + 1 by linarith)
    have key : ((c.L + Nat.ceil (2 * (c.D * s) + 1) : ℕ) : ℝ) ≤ radO c s := by
      push_cast
      linarith
    exact_mod_cast key
  have hstart (x : g.X) : ‖(Z 0 x : Amb 3) - T x‖ ≤ c.k3 / s ^ 3 := by
    have h0 : 0 ≤ c.k3 / s ^ 3 := div_nonneg (k_facts hc).2.2.2.1 (by positivity)
    by_cases hx : Near c0 (radO c s) x
    swap
    · rw [Zout 0 x hx, hToff x hx, sub_self, norm_zero]
      exact h0
    have hxB : Near c0 (radB c s) x := near_mono hx (by omega)
    have h1 := norm_insertion_sub hf hψ hs (D := c.D) p' base' finePhase sign X x
    rw [← hT, ← hb0] at h1
    have h2 := hphase sign (s⁻¹ • faceOffset p' x)
    have h3 : movePoint c s c0 x a 0 = s⁻¹ • faceOffset p' x := by
      have h4 : faceOffset p' x = faceOffset c0 x - ivec (offs c0 p') :=
        shift_offset hp'c hxB (by omega)
      unfold movePoint moveScale
      rw [zero_mul, add_zero, mul_one, sub_zero, one_smul, h4]
    have h6 : (Z 0 x : Amb 3) =
        wvec ψ c.D frame b phase' sign (s⁻¹ • faceOffset p' x) := by
      rw [Zin 0 x hx, hγ0, h3]
    rw [← h6] at h2
    have h7 : ‖(X x : Amb 3) - b0‖ ≤ 2 * (c.k1 / s ^ 3) := by
      have h8 := norm_sub_le_norm_sub_add_norm_sub (X x : Amb 3) b (b0 : Amb 3)
      rw [norm_sub_rev (b : Amb 3)] at h8
      linarith [hXb x hxB]
    have h9 := norm_sub_le_norm_sub_add_norm_sub (T x : Amb 3)
      (wvec ψ c.D frame b0 finePhase sign (s⁻¹ • faceOffset p' x)) (Z 0 x : Amb 3)
    rw [norm_sub_rev]
    have e : c.k3 / s ^ 3 = 6 * (c.k1 / s ^ 3) := by
      unfold Consts.k3
      ring
    linarith
  have Tchord (e : Bond g.fine) (h1 : Near c0 (radB c s) e.1) (h2 : Near c0 (radB c s) e.tip) :
      chord T e ≤ c.kp / s + 2 * (c.k3 / s ^ 3) := by
    have h3 := Zchord 0 (Set.left_mem_Icc.mpr zero_le_one) e h1 h2
    unfold chord at h3 ⊢
    have a1 := norm_sub_le_norm_sub_add_norm_sub (T e.1 : Amb 3) (Z 0 e.1 : Amb 3)
      (T e.tip : Amb 3)
    have a2 := norm_sub_le_norm_sub_add_norm_sub (Z 0 e.1 : Amb 3) (Z 0 e.tip : Amb 3)
      (T e.tip : Amb 3)
    have k1 := hstart e.1
    rw [norm_sub_rev] at k1
    linarith [hstart e.tip]
  have tameT : Tame c s g p X T := by
    refine ⟨hToff, fun e h1 h2 => (Tchord e h1 h2).trans ?_⟩
    have h3 : c.kp / s + 1 / s ≤ c.kc / s := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hs.le
      have h4 := (k_facts hc).2.2.2.2.1
      unfold Consts.kp Consts.kc
      linarith
    have h5 : 0 ≤ c.k3 / s ^ 3 := div_nonneg (k_facts hc).2.2.2.1 (by positivity)
    have h6 := k3_small hc hL
    linarith
  -- the coarse insertion
  have X'off (x : g.X) (hx : ¬ Near c0 (radO c s) x) : X' x = X x := by
    refine (hF.agree x fun h => hx ?_).symm
    rw [mem_ball_iff] at h
    refine near_mono h ?_
    unfold radO
    refine Nat.ceil_le_ceil ?_
    have e3 : 3 * c.L * c.D * s = 3 * (c.L * c.D * s) := by ring
    have e5 : 5 * c.L * c.D * s = 5 * (c.L * c.D * s) := by ring
    linarith
  have tameX' : Tame c s g p X X' :=
    ⟨X'off, fun e h1 h2 => (X'_chord hc hL hd hF hf hψ e h1 h2).trans (kp_le hc hL)⟩
  have tameZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Tame c s g p X (Z t) :=
    ⟨Zout t, fun e h1 h2 => (Zchord t ht e h1 h2).trans (kp_le hc hL)⟩
  have finish (x : g.X) : ‖(X' x : Amb 3) - Z 1 x‖ ≤ c.k2 / s := by
    by_cases hx : Near c0 (radO c s) x
    swap
    · rw [X'off x hx, Zout 1 x hx, sub_self, norm_zero]
      exact div_nonneg (by linarith [(k_facts hc).2.2.2.2.1]) hs.le
    have h1 := X'_profile hc hL hd hF hf hψ x (near_mono hx (by omega))
    have e : movePoint c s c0 x a 1 = (c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x := by
      unfold movePoint moveScale
      rw [sub_self, zero_smul, sub_zero, ← hc0]
      congr 2
      ring
    rw [Zin 1 x hx, hγ1, e]
    exact h1
  have speed (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (x : g.X) : ‖(Z t x : Amb 3) - Z u x‖ ≤ c.arc / 2 * |t - u| := by
    have hA := hc.A
    have hD : 0 ≤ c.D := by linarith [hc.D]
    have hsp : 28 ≤ c.speed := by
      have h3 : 0 ≤ c.A * (12 * (c.L : ℝ) ^ 2 * c.D + (c.L + 1) * (2 * c.L + 2)) := by
        positivity
      unfold Consts.speed
      linarith
    have harc : c.arc / 2 = c.speed + 4 := by
      unfold Consts.arc
      ring
    rw [harc]
    by_cases hx : Near c0 (radO c s) x
    swap
    · rw [Zout t x hx, Zout u x hx, sub_self, norm_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)
    rw [Zin t x hx, Zin u x hx]
    have h1 := norm_wvec_phase hf hψ b (γ t) (γ u) sign (movePoint c s c0 x a t)
    have h2 := norm_wvec_sub hf hψ b (γ u) sign (movePoint c s c0 x a t)
      (movePoint c s c0 x a u)
    have h3 := hγ t u
    have h4 := norm_sub_le_norm_sub_add_norm_sub
      (wvec ψ c.D frame b (γ t) sign (movePoint c s c0 x a t))
      (wvec ψ c.D frame b (γ u) sign (movePoint c s c0 x a t))
      (wvec ψ c.D frame b (γ u) sign (movePoint c s c0 x a u))
    have h5 := h2.trans (mul_le_mul_of_nonneg_left (movePoint_speed hc hL haL ht hu hx) hA.le)
    have h6 : c.A * (12 * c.L ^ 2 * c.D + 2 * c.L) ≤ c.speed - 28 := by
      unfold Consts.speed
      rw [add_sub_cancel_right]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hA.le
      have h7 : (0 : ℝ) ≤ c.L := Nat.cast_nonneg _
      nlinarith
    have h8 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (t - u))
    have h9 := abs_nonneg (t - u)
    linarith
  exact ⟨Z, exists_flat hc hL hd hF, tameT, tameX', tameZ, hstart, finish, Tchord, Zchord,
    speed, fun t ht => exists_exact hc hL hd hf hψ p b (γ t) sign haL ht (Z t) (Zin t)⟩

end

end SigmaModel.DelChildInsertionPath
