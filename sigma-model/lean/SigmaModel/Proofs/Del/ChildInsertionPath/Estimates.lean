module

public import SigmaModel.Proofs.Del.ChildInsertionPath.Setting

/-!
# The coarse fields and the two fine outputs, P2:L4012–4024

The coarse fields are extended periodically from a square, so that their chords are small
everywhere. The regular minimum depends exponentially little on the exterior, hence the fine
outputs are the predictions of the extensions up to errors which are small at large scale.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

/-! ### Radii -/

/-- Radius of the coarse square on which the chords of the coarse field are read. -/
@[expose] noncomputable def radV (c : Consts) (s : ℝ) : ℕ := Nat.ceil (19 * c.D * s)
/-- Radius of the square from which the coarse fields are extended. -/
@[expose] noncomputable def radE (c : Consts) (s : ℝ) : ℕ := Nat.ceil (15 * c.D * s)
/-- Radius of the flattened square of fine sites. -/
@[expose] noncomputable def radO (c : Consts) (s : ℝ) : ℕ := Nat.ceil (5 * c.L * c.D * s)
/-- Radius of the square of fine sites on which the fields are compared. -/
@[expose] noncomputable def radB (c : Consts) (s : ℝ) : ℕ := Nat.ceil (8 * c.L * c.D * s)

section

variable {c : Consts} {s : ℝ} {g : Grid} {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3}
  {U : Config g.X 3 → ℝ} {K : Matrix g.X g.X ℝ} {Sstar : Config g.Y 3 → Config g.X 3}
  {p : g.Y} {V V' : Config g.Y 3} {coarsePhase : Sph 2} {sign : Fin 2} {X X' : Config g.X 3}
  (hc : c.Good) (hL : Large c s) (hd : Data c s g φ ψ frame U K Sstar)
  (hF : Faces c s g ψ frame Sstar p V V' coarsePhase sign X X')
  (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ c.D c.A)

include hc hL

theorem scale_pos : 0 < s := by
  have := hc.D
  linarith [hL.hundred]

theorem d_large : 100 ≤ c.D * s :=
  hL.hundred.trans (le_mul_of_one_le_left (by linarith [hL.hundred]) hc.D)

theorem Ld_large : 10 * (c.D * s) ≤ c.L * c.D * s := by
  have h : (10 : ℝ) ≤ c.L := by exact_mod_cast hc.L
  have := d_large hc hL
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by linarith)

include hd

theorem coarse_big (n : ℕ) (h : (n : ℝ) ≤ 20 * (c.L * c.D * s)) : 1000 * n + 1000 < g.coarse := by
  have h1 := d_large hc hL
  have h2 := Ld_large hc hL
  have h3 := hd.size
  have h4 : (0 : ℝ) ≤ c.s₀ := Nat.cast_nonneg _
  have key : (1000 * (n : ℝ) + 1000) < g.coarse := by linarith
  exact_mod_cast key

omit hL in
theorem coarse_le_fine : 10 * g.coarse ≤ g.fine :=
  (Nat.mul_le_mul_right _ (hd.side ▸ hc.L)).trans hd.legal.2.2.1

omit hd in
theorem radV_le : (radV c s : ℝ) ≤ 20 * (c.D * s) := by
  have h := d_large hc hL
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 19 * c.D * s by linarith)
  unfold radV
  linarith

omit hd in
theorem radE_le : (radE c s : ℝ) ≤ 16 * (c.D * s) := by
  have h := d_large hc hL
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 15 * c.D * s by linarith)
  unfold radE
  linarith

omit hc hL hd in
theorem le_radE : 15 * (c.D * s) ≤ radE c s := by
  unfold radE
  rw [← mul_assoc]
  exact Nat.le_ceil _

theorem radV_lt : 1000 * radV c s + 1000 < g.coarse := by
  refine coarse_big hc hL hd _ ((radV_le hc hL).trans ?_)
  have := Ld_large hc hL
  have := d_large hc hL
  linarith

theorem radE_lt : 1000 * radE c s + 1000 < g.coarse := by
  refine coarse_big hc hL hd _ ((radE_le hc hL).trans ?_)
  have := Ld_large hc hL
  have := d_large hc hL
  linarith

omit hd in
theorem radE_le_radV : radE c s ≤ radV c s := by
  have := d_large hc hL
  unfold radE radV
  exact Nat.ceil_le_ceil (by linarith)

include hF

/-! ### The coarse fields -/

omit hd hF in
theorem near_base {R : ℕ} [NeZero R] (q : Site R R) {ρ : ℕ} (hρ : 4 * (c.D * s) ≤ ρ) :
    Near q ρ (baseSite c.D s q) := by
  have h := d_large hc hL
  refine near_of_cast (Nat.ceil (7 * c.D * s / 2) : ℤ) 0 (by simp [baseSite])
    (by simp [baseSite]) ?_ (by simp)
  rw [Int.natAbs_natCast, Nat.ceil_le]
  linarith

omit hd in
theorem V_bond (e : Bond g.coarse) (h1 : Near p (radV c s) e.1) (h2 : Near p (radV c s) e.tip) :
    ‖(V e.tip : Amb 3) - V e.1‖ ≤ (s ^ 4)⁻¹ := by
  have hs := scale_pos hc hL
  have hd' := d_large hc hL
  have mem (x : g.Y) (hx : Near p (radV c s) x) : x ∈ testSquare c.D s p := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 19 * c.D * s by linarith)
    have h20 := Nat.le_ceil (20 * c.D * s)
    simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have key (m : ℤ) (hm : m.natAbs ≤ radV c s) :
        |(m : ℝ) + 1 / 2| ≤ Nat.ceil (20 * c.D * s) := by
      have h1 : |(m : ℝ)| ≤ radV c s := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast hm
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      unfold radV at h1
      linarith
    rw [faceOffset_eq]
    fin_cases i <;> simp only [faceSite, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact key _ hx.1
    · exact key _ hx.2
  have h := hF.event e (mem _ h1) (mem _ h2)
  rw [Real.rpow_neg hs.le, Real.rpow_ofNat] at h
  rw [norm_sub_rev]
  exact h.le

theorem V_close (Y : g.Y) (hY : Near p (radV c s) Y) :
    ‖(V Y : Amb 3) - V (baseSite c.D s p)‖ ≤ c.kV / s ^ 3 := by
  have hs := scale_pos hc hL
  have hd' := d_large hc hL
  have hbase : Near p (radV c s) (baseSite c.D s p) := by
    refine near_base hc hL p ?_
    have := Nat.le_ceil (19 * c.D * s)
    unfold radV
    linarith
  have hR := radV_lt hc hL hd
  have h := walk_near (fun y => (V y : Amb 3)) p (radV c s) (by omega) ((s ^ 4)⁻¹)
    (V_bond hc hL hF) Y (baseSite c.D s p) hY hbase
  have hdist : siteDist Y (baseSite c.D s p) ≤ 4 * radV c s := by
    have h1 := siteDist_le_of_near (near_symm hY)
    have h2 := siteDist_le_of_near hbase
    have h3 := Bg.PathGeometry.dist_triangle Y p (baseSite c.D s p)
    omega
  refine h.trans ?_
  have h4 : (siteDist Y (baseSite c.D s p) : ℝ) ≤ c.kV * s := by
    have h1 : (siteDist Y (baseSite c.D s p) : ℝ) ≤ 4 * radV c s := by exact_mod_cast hdist
    have h2 := radV_le hc hL
    unfold Consts.kV
    linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp

theorem V_ext_bond (e : Bond g.coarse) :
    ‖(extend p (radE c s) V e.tip).1 - (extend p (radE c s) V e.1).1‖ ≤ (s ^ 4)⁻¹ := by
  have hR := radE_lt hc hL hd
  have hle := radE_le_radV hc hL
  have hs := scale_pos hc hL
  exact extend_bond p (radE c s) (by omega) (fun y => (V y : Amb 3)) _ (by positivity)
    (fun e h1 h2 => V_bond hc hL hF e (near_mono h1 hle) (near_mono h2 hle)) e

theorem V_ext_close (Y : g.Y) :
    ‖(extend p (radE c s) V Y).1 - (V (baseSite c.D s p)).1‖ ≤ c.kV / s ^ 3 := by
  obtain ⟨Z, hZ, e⟩ := extend_value p (radE c s) V Y
  rw [e]
  exact V_close hc hL hd hF Z (near_mono hZ (radE_le_radV hc hL))

include hf hψ

omit hd in
theorem V'_near (Y : g.Y) :
    ‖(V' Y : Amb 3) - wvec ψ c.D frame (V (baseSite c.D s p)) coarsePhase sign
      (s⁻¹ • faceOffset p Y)‖ = ‖(V Y : Amb 3) - V (baseSite c.D s p)‖ := by
  rw [hF.eq]
  exact norm_insertion_sub hf hψ (scale_pos hc hL) _ _ _ _ _ _

theorem V'_bond (e : Bond g.coarse) (h1 : Near p (radE c s) e.1) (h2 : Near p (radE c s) e.tip) :
    ‖(V' e.tip : Amb 3) - V' e.1‖ ≤ c.kp / s := by
  have hs := scale_pos hc hL
  have hR := radE_lt hc hL hd
  have hle := radE_le_radV hc hL
  have a1 := (V'_near hc hL hF hf hψ e.1).trans_le
    (V_close hc hL hd hF _ (near_mono h1 hle))
  have a2 := (V'_near hc hL hF hf hψ e.tip).trans_le
    (V_close hc hL hd hF _ (near_mono h2 hle))
  set b := V (baseSite c.D s p) with hb
  have hw := norm_wvec_sub hf hψ b coarsePhase sign (s⁻¹ • faceOffset p e.tip)
    (s⁻¹ • faceOffset p e.1)
  have hn := norm_faceOffset_bond e h1 (by omega)
  have hw' : ‖wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.tip) -
      wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.1)‖ ≤ c.A / s := by
    refine hw.trans ?_
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hn) hc.A.le
  have hsm : 2 * (c.kV / s ^ 3) ≤ 1 / s := by
    have h1 := hL.big
    have h2 : 0 ≤ c.k3 := by
      have := hc.Bp
      have := hc.D
      unfold Consts.k3 Consts.k1 Consts.SP Consts.kV
      have := expMass_nonneg c.a
      positivity
    have h3 : 160 * c.D ≤ s ^ 2 := by
      have h4 := hL.hundred
      nlinarith
    rw [show 2 * (c.kV / s ^ 3) = 160 * c.D / s ^ 2 / s by unfold Consts.kV; field_simp; ring]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr h3) hs.le
  have key := norm_sub_le_norm_sub_add_norm_sub (V' e.tip : Amb 3)
    (wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.tip)) (V' e.1 : Amb 3)
  have key' := norm_sub_le_norm_sub_add_norm_sub
    (wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.tip))
    (wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.1)) (V' e.1 : Amb 3)
  rw [norm_sub_rev (wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p e.1))] at key'
  have e1 : c.kp / s = c.A / s + 1 / s := by
    unfold Consts.kp
    ring
  linarith

theorem V'_ext_bond (e : Bond g.coarse) :
    ‖(extend p (radE c s) V' e.tip).1 - (extend p (radE c s) V' e.1).1‖ ≤ c.kp / s := by
  have hR := radE_lt hc hL hd
  have hs := scale_pos hc hL
  have : 0 ≤ c.kp := by
    have := hc.A
    unfold Consts.kp
    positivity
  exact extend_bond p (radE c s) (by omega) (fun y => (V' y : Amb 3)) _ (by positivity)
    (V'_bond hc hL hd hF hf hψ) e

/-! ### The fine sites of the big square -/

omit hF hf hψ in
theorem fine_index (q : g.Y) (x : g.X) (hx : Near (refineCorner g q) (radB c s) x) :
    ∃ n : ℕ, (n : ℝ) ≤ 8 * (c.D * s) + 3 ∧ Near q n (g.index x) ∧
      |(offs (refineCorner g q) x).1 - c.L * (offs q (g.index x)).1| ≤ 3 * c.L ∧
      |(offs (refineCorner g q) x).2 - c.L * (offs q (g.index x)).2| ≤ 3 * c.L := by
  have hd' := d_large hc hL
  have hLd := Ld_large hc hL
  have hL10 : (10 : ℝ) ≤ c.L := by exact_mod_cast hc.L
  have hL0 : 0 < c.L := by
    have := hc.L
    omega
  have hn : ((radB c s / g.L + 2 : ℕ) : ℝ) ≤ 8 * (c.D * s) + 3 := by
    have h1 : ((radB c s / g.L : ℕ) : ℝ) ≤ radB c s / c.L := by
      rw [hd.side]
      exact Nat.cast_div_le
    have h2 : (radB c s : ℝ) ≤ 8 * (c.L * c.D * s) + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * c.L * c.D * s by linarith)
      unfold radB
      linarith
    have h3 : (radB c s : ℝ) / c.L ≤ 8 * (c.D * s) + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (8 * (c.D * s) + 1) * (c.L : ℝ) = 8 * (c.L * c.D * s) + c.L := by ring
      linarith
    push_cast
    linarith
  have hbig := coarse_big hc hL hd (radB c s / g.L + 2) (hn.trans (by linarith))
  have h := index_lift hd.legal q x (ρ := radB c s) (by omega) (by omega) hx
  rw [hd.side] at h hn
  exact ⟨_, hn, h⟩

omit hF hf hψ in
/-- Exponential locality of the regular minimum, P2:L4016. -/
theorem minimum_local (W W₀ : Config g.Y 3) (q : g.Y)
    (hW : W ∈ Compact.chart (4 * c.tests.τ)) (hW₀ : W₀ ∈ Compact.chart (4 * c.tests.τ))
    (h : ∀ Y, Near q (radE c s) Y → W Y = W₀ Y) (x : g.X)
    (hx : Near (refineCorner g q) (radB c s) x) :
    dist (Sstar W x) (Sstar W₀ x) ≤ c.Cq * Real.exp (-c.ac * s) := by
  have hs := scale_pos hc hL
  have hd' := d_large hc hL
  set A : Finset g.Y := Finset.univ.filter fun Y => W Y ≠ W₀ Y with hA
  by_cases hne : A.Nonempty
  swap
  · have : W = W₀ := by
      funext Y
      by_contra hY
      exact hne ⟨Y, by simpa [hA] using hY⟩
    rw [this, dist_self]
    exact mul_nonneg hc.Cq (Real.exp_nonneg _)
  refine (hd.local_min W hW W₀ hW₀ A hne
    (fun Y hY => by simpa [hA] using hY) x).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.Cq
  refine mul_le_mul_of_nonpos_left ?_ (by linarith [hc.ac])
  obtain ⟨n, hn, hidx, _⟩ := fine_index hc hL hd q x hx
  have hsd : Nat.ceil s ≤ Hist.setDistance {g.index x} A := by
    have hp : ({g.index x} ×ˢ A).Nonempty := (Finset.singleton_nonempty _).product hne
    unfold Hist.setDistance
    rw [dite_eq_left hp]
    refine Finset.le_inf' _ _ fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
    rw [Finset.mem_singleton] at hz1
    rw [hz1]
    by_contra hlt
    have h1 := near_of_siteDist_le (x := g.index x) (y := z.2) (ρ := Nat.ceil s) (by omega)
    have h2 := near_trans hidx h1
    have h3 : n + Nat.ceil s ≤ radE c s := by
      have h4 := Nat.ceil_lt_add_one hs.le
      have h5 : s ≤ c.D * s := le_mul_of_one_le_left hs.le hc.D
      have h6 := le_radE (c := c) (s := s)
      have key : ((n + Nat.ceil s : ℕ) : ℝ) ≤ radE c s := by
        push_cast
        linarith
      exact_mod_cast key
    have h7 := h z.2 (near_mono h2 h3)
    rw [hA, Finset.mem_filter] at hz2
    exact hz2.2 h7
  exact (Nat.le_ceil s).trans (by exact_mod_cast hsd)

omit hF hf hψ in
omit hc hL in
theorem predict_sub (W : Config g.Y 3) (x : g.X) (v : Amb 3) :
    g.predict φ K W x - v = ∑ Y, g.P φ K x Y • ((W Y : Amb 3) - v) := by
  unfold Grid.predict
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd.sum_one, one_smul]

omit hc hL hF hf hψ in
/-- A fine output is close to the prediction of the extension of its coarse field. -/
private theorem output_near (hc : c.Good) (hL : Large c s) {W W₀ : Config g.Y 3}
    {Z : Config g.X 3} (q : g.Y) (hW : W ∈ Compact.chart (4 * c.tests.τ))
    (hW₀ : W₀ ∈ Compact.chart (4 * c.tests.τ)) (h : ∀ Y, Near q (radE c s) Y → W Y = W₀ Y)
    (x : g.X) (hx : Near (refineCorner g q) (radB c s) x)
    (hZ : dist (Z x) (Sstar W x) ≤ s ^ (-6 : ℝ)) (dv : ℝ) (hdv : 0 ≤ dv)
    (hch : ∀ e : Bond g.coarse, chord W₀ e ≤ dv) :
    ‖(Z x : Amb 3) - g.predict φ K W₀ x‖ ≤
      (s ^ 6)⁻¹ + c.Cq * Real.exp (-c.ac * s) + c.Cq / 2 * dv ^ 2 := by
  have hs := scale_pos hc hL
  have h1 : ‖(Z x : Amb 3) - Sstar W x‖ ≤ (s ^ 6)⁻¹ := by
    rw [Real.rpow_neg hs.le, Real.rpow_ofNat, Subtype.dist_eq, dist_eq_norm] at hZ
    exact hZ
  have h2 := minimum_local hc hL hd W W₀ q hW hW₀ h x hx
  rw [Subtype.dist_eq, dist_eq_norm] at h2
  have h3 := hd.near W₀ hW₀ dv hdv hch x
  have a := norm_sub_le_norm_sub_add_norm_sub (Z x : Amb 3) (Sstar W x) (g.predict φ K W₀ x)
  have b := norm_sub_le_norm_sub_add_norm_sub (Sstar W x : Amb 3) (Sstar W₀ x)
    (g.predict φ K W₀ x)
  linarith

/-! ### The charts of the coarse fields -/

omit hc hd hF hf hψ in
theorem small_of_theta {t : ℝ} (ht : t ≤ c.kc / s) :
    t ≤ c.tests.τ / 8 ∧ t ≤ c.tests.ε / 2 ∧ t ≤ c.tests.δ ∧ t ≤ 1 := by
  have h := ht.trans hL.theta
  unfold Consts.theta at h
  simp only [le_min_iff] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

omit hd hF hf hψ hL in
theorem k_facts : 0 ≤ c.kV ∧ 0 ≤ c.SP ∧ 1 ≤ c.k1 ∧ 0 ≤ c.k3 ∧ 2 ≤ c.k2 ∧ 1 ≤ c.kp ∧
    c.kp ≤ c.kc ∧ 1 ≤ c.kc := by
  have hA := hc.A
  have hD := hc.D
  have hBp := hc.Bp
  have ha := hc.a
  have hm := expMass_nonneg c.a
  have hm2 := expMass_nonneg (c.a / 2)
  have hV : 0 ≤ c.kV := by unfold Consts.kV; positivity
  have hSP : 0 ≤ c.SP := by unfold Consts.SP; positivity
  have h1 : 1 ≤ c.k1 := by
    unfold Consts.k1
    linarith [mul_nonneg hSP hV]
  have hp : 1 ≤ c.kp := by unfold Consts.kp; linarith
  have h2 : 2 ≤ c.k2 := by
    have : 0 ≤ c.Bp * c.kp * (expMass (c.a / 2) / (c.a / 2)) := by
      have : 0 ≤ c.kp := by linarith
      positivity
    unfold Consts.k2
    linarith
  have h3 : c.kp ≤ c.kc := by
    unfold Consts.kp Consts.kc
    linarith
  refine ⟨hV, hSP, h1, ?_, h2, hp, h3, hp.trans h3⟩
  unfold Consts.k3
  linarith

omit hd hF hf hψ in
theorem pow_facts : (s ^ 4)⁻¹ ≤ 1 / s ∧ (s ^ 4)⁻¹ ≤ (s ^ 3)⁻¹ := by
  have hs := scale_pos hc hL
  have h1 : (1 : ℝ) ≤ s := by linarith [hL.hundred]
  constructor
  · rw [one_div]
    exact inv_anti₀ hs (le_self_pow₀ h1 four_ne_zero)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))

omit hf hψ in
theorem chart_coarse :
    V ∈ Compact.chart (4 * c.tests.τ) ∧ extend p (radE c s) V ∈ Compact.chart (4 * c.tests.τ) ∧
      V' ∈ Compact.chart (4 * c.tests.τ) := by
  have hs := scale_pos hc hL
  have hτ := hc.τ
  refine ⟨fun e => (hd.chordV V hF.cutV e).trans_lt (by linarith), fun e => ?_,
    fun e => (hd.chordV V' hF.cutV' e).trans_lt (by linarith)⟩
  have h1 := V_ext_bond hc hL hd hF e
  rw [norm_sub_rev] at h1
  have h2 : (s ^ 4)⁻¹ ≤ c.kc / s :=
    (pow_facts hc hL).1.trans (div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.2 hs.le)
  have h3 := (small_of_theta hL h2).1
  change ‖_‖ < _
  exact (h1.trans h3).trans_lt (by linarith)

theorem chart_coarse' : extend p (radE c s) V' ∈ Compact.chart (4 * c.tests.τ) := by
  have hs := scale_pos hc hL
  have hτ := hc.τ
  intro e
  have h1 := V'_ext_bond hc hL hd hF hf hψ e
  rw [norm_sub_rev] at h1
  have h2 : c.kp / s ≤ c.kc / s :=
    div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.1 hs.le
  have h3 := (small_of_theta hL h2).1
  change ‖_‖ < _
  exact (h1.trans h3).trans_lt (by linarith)

/-! ### The fine outputs -/

omit hf hψ in
theorem X_predict (x : g.X) (hx : Near (refineCorner g p) (radB c s) x) :
    ‖(X x : Amb 3) - g.predict φ K (extend p (radE c s) V) x‖ ≤ c.err1 s := by
  have hs := scale_pos hc hL
  have hwin : g.index x ∈ Compact.ball p (Nat.ceil (10 * c.D * s)) := by
    obtain ⟨n, hn, hidx, _⟩ := fine_index hc hL hd p x hx
    refine mem_ball_iff.mpr (near_mono hidx ?_)
    have h1 := d_large hc hL
    have h2 := Nat.le_ceil (10 * c.D * s)
    have key : (n : ℝ) ≤ Nat.ceil (10 * c.D * s) := by linarith
    exact_mod_cast key
  have h := output_near hd hc hL (W := V) (W₀ := extend p (radE c s) V) (Z := X) p
    (chart_coarse hc hL hd hF).1 (chart_coarse hc hL hd hF).2.1
    (fun Y hY => (extend_eq V hY).symm) x hx (hF.window x hwin).1 ((s ^ 4)⁻¹) (by positivity)
    (fun e => by
      unfold chord
      rw [norm_sub_rev]
      exact V_ext_bond hc hL hd hF e)
  refine h.trans_eq ?_
  unfold Consts.err1
  rw [inv_pow, ← pow_mul]

theorem X'_predict (x : g.X) (hx : Near (refineCorner g p) (radB c s) x) :
    ‖(X' x : Amb 3) - g.predict φ K (extend p (radE c s) V') x‖ ≤ c.err2 s := by
  have hs := scale_pos hc hL
  have hwin : g.index x ∈ Compact.ball p (Nat.ceil (10 * c.D * s)) := by
    obtain ⟨n, hn, hidx, _⟩ := fine_index hc hL hd p x hx
    refine mem_ball_iff.mpr (near_mono hidx ?_)
    have h1 := d_large hc hL
    have h2 := Nat.le_ceil (10 * c.D * s)
    have key : (n : ℝ) ≤ Nat.ceil (10 * c.D * s) := by linarith
    exact_mod_cast key
  have hkp : 0 ≤ c.kp := by
    have := (k_facts hc).2.2.2.2.2.1
    linarith
  exact output_near hd hc hL (W := V') (W₀ := extend p (radE c s) V') (Z := X') p
    (chart_coarse hc hL hd hF).2.2 (chart_coarse' hc hL hd hF hf hψ)
    (fun Y hY => (extend_eq V' hY).symm) x hx (hF.window x hwin).2 (c.kp / s) (by positivity)
    (fun e => by
      unfold chord
      rw [norm_sub_rev]
      exact V'_ext_bond hc hL hd hF hf hψ e)

omit hf hψ in
/-- The first output is close to the coarse base, P2:L4020. -/
theorem X_base (x : g.X) (hx : Near (refineCorner g p) (radB c s) x) :
    ‖(X x : Amb 3) - V (baseSite c.D s p)‖ ≤ c.k1 / s ^ 3 := by
  have hs := scale_pos hc hL
  set b := (V (baseSite c.D s p) : Amb 3) with hb
  have h1 := X_predict hc hL hd hF x hx
  have h2 : c.err1 s ≤ 1 / s ^ 3 := by
    have h3 := hL.err1
    have h4 := (pow_facts hc hL).2
    have h5 : 0 ≤ (s ^ 4)⁻¹ := by positivity
    rw [one_div]
    linarith
  have h6 : ‖g.predict φ K (extend p (radE c s) V) x - b‖ ≤ c.SP * c.kV / s ^ 3 := by
    rw [predict_sub hd]
    have key (Y : g.Y) : ‖g.P φ K x Y • ((extend p (radE c s) V Y).1 - b)‖ ≤
        c.Bp * Real.exp (-c.a * siteDist (g.index x) Y) * (c.kV / s ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      have := hc.Bp
      exact mul_le_mul (hd.weight x Y) (V_ext_close hc hL hd hF Y) (norm_nonneg _)
        (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => key Y).trans ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold Consts.SP
    rw [mul_div_assoc]
    have := (k_facts hc).1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_exp_le hc.a _) hc.Bp.le) (by positivity)
  have a := norm_sub_le_norm_sub_add_norm_sub (X x : Amb 3)
    (g.predict φ K (extend p (radE c s) V) x) b
  have e : c.k1 / s ^ 3 = c.SP * c.kV / s ^ 3 + 1 / s ^ 3 := by
    unfold Consts.k1
    ring
  linarith

omit hf hψ in
/-- The chords of the first output, P2:L4021–4023. -/
theorem X_chord (e : Bond g.fine) (h1 : Near (refineCorner g p) (radB c s) e.1)
    (h2 : Near (refineCorner g p) (radB c s) e.tip) : chord X e < (s ^ 4)⁻¹ := by
  have hs := scale_pos hc hL
  have a1 := X_predict hc hL hd hF e.1 h1
  have a2 := X_predict hc hL hd hF e.tip h2
  have hp := hd.predict (extend p (radE c s) V) ((s ^ 4)⁻¹) (by positivity)
    (fun e => by
      unfold chord
      rw [norm_sub_rev]
      exact V_ext_bond hc hL hd hF e) e
  have h3 : c.Cpred / c.L * (s ^ 4)⁻¹ ≤ 1 / 3 * (s ^ 4)⁻¹ :=
    mul_le_mul_of_nonneg_right hc.Cpred.le (by positivity)
  have h4 : (0 : ℝ) < (s ^ 4)⁻¹ := by positivity
  have h5 := hL.err1
  unfold chord
  have a := norm_sub_le_norm_sub_add_norm_sub (X e.1 : Amb 3)
    (g.predict φ K (extend p (radE c s) V) e.1) (X e.tip : Amb 3)
  have b := norm_sub_le_norm_sub_add_norm_sub (g.predict φ K (extend p (radE c s) V) e.1)
    (g.predict φ K (extend p (radE c s) V) e.tip) (X e.tip : Amb 3)
  rw [norm_sub_rev (g.predict φ K (extend p (radE c s) V) e.tip)] at b
  linarith

omit hd hF hf hψ in
private theorem err2_le : c.err2 s ≤ 1 / (4 * s) := by
  have hs := scale_pos hc hL
  rw [le_div_iff₀ (by positivity)]
  linarith [hL.err2]

theorem X'_chord (e : Bond g.fine) (h1 : Near (refineCorner g p) (radB c s) e.1)
    (h2 : Near (refineCorner g p) (radB c s) e.tip) : chord X' e ≤ c.kp / s := by
  have hs := scale_pos hc hL
  have hkp := (k_facts hc).2.2.2.2.2.1
  have a1 := X'_predict hc hL hd hF hf hψ e.1 h1
  have a2 := X'_predict hc hL hd hF hf hψ e.tip h2
  have hp := hd.predict (extend p (radE c s) V') (c.kp / s)
    (div_nonneg (by linarith) hs.le)
    (fun e => by
      unfold chord
      rw [norm_sub_rev]
      exact V'_ext_bond hc hL hd hF hf hψ e) e
  have h3 : c.Cpred / c.L * (c.kp / s) ≤ 1 / 3 * (c.kp / s) :=
    mul_le_mul_of_nonneg_right hc.Cpred.le (div_nonneg (by linarith) hs.le)
  have h4 := err2_le hc hL
  have h5 : 1 / (4 * s) ≤ c.kp / s / 4 := by
    rw [show (1 : ℝ) / (4 * s) = 1 / s / 4 by ring]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hkp hs.le) (by norm_num)
  have h6 : 0 ≤ c.kp / s := div_nonneg (by linarith) hs.le
  unfold chord
  have a := norm_sub_le_norm_sub_add_norm_sub (X' e.1 : Amb 3)
    (g.predict φ K (extend p (radE c s) V') e.1) (X' e.tip : Amb 3)
  have b := norm_sub_le_norm_sub_add_norm_sub (g.predict φ K (extend p (radE c s) V') e.1)
    (g.predict φ K (extend p (radE c s) V') e.tip) (X' e.tip : Amb 3)
  rw [norm_sub_rev (g.predict φ K (extend p (radE c s) V') e.tip)] at b
  linarith

omit hL hF hf hψ in
/-- The prediction of a coarse field with small chords follows its value at the parent. -/
private theorem predict_parent (W : Config g.Y 3) (u : ℝ) (hu : 0 ≤ u)
    (hW : ∀ e : Bond g.coarse, ‖(W e.tip : Amb 3) - W e.1‖ ≤ u) (x : g.X) :
    ‖g.predict φ K W x - W (g.index x)‖ ≤
      c.Bp * (expMass (c.a / 2) / (c.a / 2)) * u := by
  rw [predict_sub hd]
  have key (Y : g.Y) : ‖g.P φ K x Y • ((W Y : Amb 3) - W (g.index x))‖ ≤
      c.Bp * u * (Real.exp (-(2 * (c.a / 2)) * siteDist (g.index x) Y) *
        siteDist (g.index x) Y) := by
    have h1 := walk_all (fun y => (W y : Amb 3)) u hW Y (g.index x)
    have h2 : siteDist Y (g.index x) = siteDist (g.index x) Y :=
      Bg.PathGeometry.dist_comm _ _
    rw [h2] at h1
    rw [norm_smul, Real.norm_eq_abs]
    have := hc.Bp
    refine (mul_le_mul (hd.weight x Y) h1 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show 2 * (c.a / 2) = c.a by ring]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => key Y).trans ?_)
  rw [← Finset.mul_sum]
  have := hc.Bp
  have ha : 0 < c.a / 2 := by linarith [hc.a]
  refine (mul_le_mul_of_nonneg_left (sum_exp_mul_dist_le ha (g.index x))
    (by positivity)).trans_eq ?_
  ring

omit hc hL hd hF hf hψ in
private theorem offset_close (hc : c.Good) (n k : ℤ × ℤ)
    (h1 : |n.1 - c.L * k.1| ≤ 3 * c.L) (h2 : |n.2 - c.L * k.2| ≤ 3 * c.L) :
    ‖faceSite k - (c.L : ℝ)⁻¹ • faceSite n‖ ≤ 8 := by
  have hL10 : (10 : ℝ) ≤ c.L := by exact_mod_cast hc.L
  have key (m j : ℤ) (h : |m - c.L * j| ≤ 3 * c.L) :
      |((j : ℝ) + 1 / 2) - (c.L : ℝ)⁻¹ * ((m : ℝ) + 1 / 2)| ≤ 4 := by
    have h' : |(m : ℝ) - c.L * j| ≤ 3 * c.L := by exact_mod_cast h
    rw [abs_le] at h'
    have e : ((j : ℝ) + 1 / 2) - (c.L : ℝ)⁻¹ * ((m : ℝ) + 1 / 2) =
        (c.L * j + c.L / 2 - m - 1 / 2) / c.L := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (by linarith : (0 : ℝ) < c.L), div_le_iff₀ (by linarith),
      abs_le]
    constructor <;> linarith
  have e : faceSite k - (c.L : ℝ)⁻¹ • faceSite n = WithLp.toLp 2
      ![((k.1 : ℝ) + 1 / 2) - (c.L : ℝ)⁻¹ * ((n.1 : ℝ) + 1 / 2),
        ((k.2 : ℝ) + 1 / 2) - (c.L : ℝ)⁻¹ * ((n.2 : ℝ) + 1 / 2)] := by
    ext i
    fin_cases i <;> simp [faceSite]
  rw [e]
  exact (norm_toLp_two_le _ _).trans (by linarith [key _ _ h1, key _ _ h2])

/-- The second output is close to the exact profile at the child corner, P2:L4023–4024. -/
theorem X'_profile (x : g.X) (hx : Near (refineCorner g p) (radB c s) x) :
    ‖(X' x : Amb 3) - wvec ψ c.D frame (V (baseSite c.D s p)) coarsePhase sign
      ((c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x)‖ ≤ c.k2 / s := by
  have hs := scale_pos hc hL
  set b := V (baseSite c.D s p) with hb
  set W := extend p (radE c s) V' with hW
  obtain ⟨n, hn, hidx, c1, c2⟩ := fine_index hc hL hd p x hx
  have hnE : n ≤ radE c s := by
    have h1 := d_large hc hL
    have h2 := le_radE (c := c) (s := s)
    have key : (n : ℝ) ≤ radE c s := by linarith
    exact_mod_cast key
  have hkp : 0 ≤ c.kp := by
    have := (k_facts hc).2.2.2.2.2.1
    linarith
  have a1 := X'_predict hc hL hd hF hf hψ x hx
  have a2 := predict_parent hc hd W (c.kp / s) (div_nonneg hkp hs.le)
    (V'_ext_bond hc hL hd hF hf hψ) x
  have a3 : ‖(W (g.index x) : Amb 3) - wvec ψ c.D frame b coarsePhase sign
      (s⁻¹ • faceOffset p (g.index x))‖ ≤ 1 / s := by
    rw [hW, extend_eq V' (near_mono hidx hnE), hb, V'_near hc hL hF hf hψ]
    refine (V_close hc hL hd hF _ (near_mono hidx (hnE.trans (radE_le_radV hc hL)))).trans ?_
    have h3 : c.kV ≤ s ^ 2 := by
      have h4 := hL.big
      have h5 := (k_facts hc).2.2.2.1
      have h6 := hL.hundred
      have h7 := hc.D
      unfold Consts.kV
      nlinarith
    rw [show c.kV / s ^ 3 = c.kV / s ^ 2 / s by field_simp]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr h3) hs.le
  have a4 : ‖wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p (g.index x)) -
      wvec ψ c.D frame b coarsePhase sign
        ((c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x)‖ ≤ 8 * c.A / s := by
    refine (norm_wvec_sub hf hψ _ _ _ _ _).trans ?_
    have e : s⁻¹ • faceOffset p (g.index x) -
        (c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x =
        s⁻¹ • (faceSite (offs p (g.index x)) -
          (c.L : ℝ)⁻¹ • faceSite (offs (refineCorner g p) x)) := by
      rw [faceOffset_eq, faceOffset_eq, smul_sub, smul_smul, mul_inv, mul_comm s⁻¹]
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    have h8 := offset_close hc _ _ c1 c2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity))
      hc.A.le).trans_eq ?_
    ring
  have a5 := err2_le hc hL
  have t1 := norm_sub_le_norm_sub_add_norm_sub (X' x : Amb 3) (g.predict φ K W x)
    (wvec ψ c.D frame b coarsePhase sign
      ((c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (g.predict φ K W x) (W (g.index x) : Amb 3)
    (wvec ψ c.D frame b coarsePhase sign
      ((c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x))
  have t3 := norm_sub_le_norm_sub_add_norm_sub (W (g.index x) : Amb 3)
    (wvec ψ c.D frame b coarsePhase sign (s⁻¹ • faceOffset p (g.index x)))
    (wvec ψ c.D frame b coarsePhase sign
      ((c.L * s : ℝ)⁻¹ • faceOffset (refineCorner g p) x))
  have e : c.k2 / s = 1 / s + c.Bp * (expMass (c.a / 2) / (c.a / 2)) * (c.kp / s) + 1 / s +
      8 * c.A / s := by
    unfold Consts.k2
    ring
  have h9 : 1 / (4 * s) ≤ 1 / s := by
    exact div_le_div_of_nonneg_left zero_le_one hs (by linarith)
  linarith

end

end SigmaModel.DelChildInsertionPath
