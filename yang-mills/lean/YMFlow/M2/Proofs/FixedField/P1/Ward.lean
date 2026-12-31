module

public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.Series.Series01

/-!
# l.fixedfield (i), helper: Ward identities at fields of polynomial growth

For a form `D` of degree two with `‖D(g,g')‖ ≤ Me^{-c(|g|+|g'|)}` the pairing
`Q(v,w) = Σ_{g,g'} D(g,g')[v_g, w_{g'}]` converges absolutely for fields of polynomial growth (`summable_Q`) and is
bilinear (`Q_add_left`, `Q_smul_left`, …). If `D(∇φ, A) = 0` for finitely supported `φ`, `A`, then
`Q(∇Ψ, w) = 0` for every `Ψ` of polynomial growth (`Q_grad_left`): summing by parts link by link, the coefficient of
`Ψ(x)` is `D(∇(Ψ(x)1_x), 1_{g'})`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N : ℕ}

/-! ## Bilinear maps of two variables -/

theorem cmm2_add_left (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (a a' b : Lie N) :
    f ![a + a', b] = f ![a, b] + f ![a', b] := by
  have h := f.map_update_add ![a, b] 0 a a'
  have e1 : Function.update ![a, b] 0 (a + a') = ![a + a', b] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 0 a = ![a, b] := by funext i; fin_cases i <;> simp
  have e3 : Function.update ![a, b] 0 a' = ![a', b] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, e3] at h

theorem cmm2_add_right (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (a b b' : Lie N) :
    f ![a, b + b'] = f ![a, b] + f ![a, b'] := by
  have h := f.map_update_add ![a, b] 1 b b'
  have e1 : Function.update ![a, b] 1 (b + b') = ![a, b + b'] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> simp
  have e3 : Function.update ![a, b] 1 b' = ![a, b'] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, e3] at h

theorem cmm2_smul_left (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (s : ℝ) (a b : Lie N) :
    f ![s • a, b] = s * f ![a, b] := by
  have h := f.map_update_smul ![a, b] 0 s a
  have e1 : Function.update ![a, b] 0 (s • a) = ![s • a, b] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 0 a = ![a, b] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, smul_eq_mul] at h

theorem cmm2_smul_right (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (s : ℝ) (a b : Lie N) :
    f ![a, s • b] = s * f ![a, b] := by
  have h := f.map_update_smul ![a, b] 1 s b
  have e1 : Function.update ![a, b] 1 (s • b) = ![a, s • b] := by funext i; fin_cases i <;> simp
  have e2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> simp
  rwa [e1, e2, smul_eq_mul] at h

theorem abs_cmm2_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (a b : Lie N) :
    |f ![a, b]| ≤ ‖f‖ * ‖a‖ * ‖b‖ := by
  have h := f.le_opNorm ![a, b]
  rw [Fin.prod_univ_two] at h
  simpa [mul_assoc, Real.norm_eq_abs] using h

/-! ## Summability -/

theorem summable_link_pow_exp {c : ℝ} (hc : 0 < c) (q : ℕ) :
    Summable fun e : Link ℤ => (1 + (pdist e.1 0 : ℝ)) ^ q * Real.exp (-(c * pdist e.1 0)) := by
  have h := Summable.mul_of_nonneg (YMFlow.Lib.Series.summable_pow_exp hc q)
    (Summable.of_finite (f := fun _ : Dir => (1 : ℝ))) (fun z => by positivity) (fun _ => zero_le_one)
  simpa using h

/-- Exponential decay of a form of degree two from the origin. -/
def Dec2 (D : Form N 2) (c M : ℝ) : Prop :=
  ∀ g g' : Link ℤ, ‖D ![g, g']‖ ≤ M * Real.exp (-(c * ((pdist g.1 0 : ℝ) + pdist g'.1 0)))

theorem summable_Q_norm {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {v w : Field ℤ (Lie N)}
    (hv : GrowsPoly v) (hw : GrowsPoly w) :
    Summable fun gg : Link ℤ × Link ℤ => ‖D ![gg.1, gg.2]‖ * ‖v gg.1‖ * ‖w gg.2‖ := by
  obtain ⟨Cv, qv, hv⟩ := hv
  obtain ⟨Cw, qw, hw⟩ := hw
  have hS := Summable.mul_of_nonneg (summable_link_pow_exp hc qv) (summable_link_pow_exp hc qw)
    (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun gg => ?_) (hS.mul_left (|M| * |Cv| * |Cw|))
  have h1 := hD gg.1 gg.2
  have h2 := hv gg.1
  have h3 := hw gg.2
  set a : ℝ := (pdist gg.1.1 0 : ℝ)
  set b : ℝ := (pdist gg.2.1 0 : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hE : Real.exp (-(c * (a + b))) = Real.exp (-(c * a)) * Real.exp (-(c * b)) := by
    rw [← Real.exp_add]; ring_nf
  have h1' : ‖D ![gg.1, gg.2]‖ ≤ |M| * (Real.exp (-(c * a)) * Real.exp (-(c * b))) :=
    h1.trans (by rw [hE]; exact mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
  have h2' : ‖v gg.1‖ ≤ |Cv| * (1 + a) ^ qv :=
    h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h3' : ‖w gg.2‖ ≤ |Cw| * (1 + b) ^ qw :=
    h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc ‖D ![gg.1, gg.2]‖ * ‖v gg.1‖ * ‖w gg.2‖
      ≤ (|M| * (Real.exp (-(c * a)) * Real.exp (-(c * b)))) * (|Cv| * (1 + a) ^ qv) * (|Cw| * (1 + b) ^ qw) := by
        gcongr
    _ = |M| * |Cv| * |Cw| * ((1 + a) ^ qv * Real.exp (-(c * a)) * ((1 + b) ^ qw * Real.exp (-(c * b)))) := by ring

/-- The pairing `Q(v,w) = Σ_{g,g'} D(g,g')[v_g, w_{g'}]`. -/
def Qp (D : Form N 2) (v w : Field ℤ (Lie N)) : ℝ :=
  ∑' gg : Link ℤ × Link ℤ, D ![gg.1, gg.2] ![v gg.1, w gg.2]

theorem summable_Q {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {v w : Field ℤ (Lie N)}
    (hv : GrowsPoly v) (hw : GrowsPoly w) :
    Summable fun gg : Link ℤ × Link ℤ => D ![gg.1, gg.2] ![v gg.1, w gg.2] :=
  Summable.of_norm_bounded (summable_Q_norm hD hc hv hw) fun gg => by
    rw [Real.norm_eq_abs]; exact abs_cmm2_le _ _ _

theorem growsPoly_add {v v' : Field ℤ (Lie N)} (hv : GrowsPoly v) (hv' : GrowsPoly v') : GrowsPoly (v + v') := by
  obtain ⟨C, q, h⟩ := hv
  obtain ⟨C', q', h'⟩ := hv'
  refine ⟨|C| + |C'|, q + q', fun e => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + pdist e.1 0 := by linarith [(Nat.cast_nonneg (pdist e.1 0) : (0 : ℝ) ≤ _)]
  have p1 : (1 + (pdist e.1 0 : ℝ)) ^ q ≤ (1 + pdist e.1 0) ^ (q + q') := pow_le_pow_right₀ hx (by omega)
  have p2 : (1 + (pdist e.1 0 : ℝ)) ^ q' ≤ (1 + pdist e.1 0) ^ (q + q') := pow_le_pow_right₀ hx (by omega)
  calc ‖(v + v') e‖ ≤ ‖v e‖ + ‖v' e‖ := norm_add_le _ _
    _ ≤ |C| * (1 + pdist e.1 0) ^ (q + q') + |C'| * (1 + pdist e.1 0) ^ (q + q') := by
        gcongr
        · exact (h e).trans (mul_le_mul (le_abs_self _) p1 (by positivity) (abs_nonneg _))
        · exact (h' e).trans (mul_le_mul (le_abs_self _) p2 (by positivity) (abs_nonneg _))
    _ = (|C| + |C'|) * (1 + pdist e.1 0) ^ (q + q') := by ring

theorem growsPoly_smul {v : Field ℤ (Lie N)} (s : ℝ) (hv : GrowsPoly v) : GrowsPoly (s • v) := by
  obtain ⟨C, q, h⟩ := hv
  refine ⟨|s| * C, q, fun e => ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h e) (abs_nonneg _)

theorem Q_add_left {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {v v' w : Field ℤ (Lie N)}
    (hv : GrowsPoly v) (hv' : GrowsPoly v') (hw : GrowsPoly w) : Qp D (v + v') w = Qp D v w + Qp D v' w := by
  unfold Qp
  rw [← (summable_Q hD hc hv hw).tsum_add (summable_Q hD hc hv' hw)]
  exact tsum_congr fun gg => cmm2_add_left _ _ _ _

theorem Q_add_right {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {v w w' : Field ℤ (Lie N)}
    (hv : GrowsPoly v) (hw : GrowsPoly w) (hw' : GrowsPoly w') : Qp D v (w + w') = Qp D v w + Qp D v w' := by
  unfold Qp
  rw [← (summable_Q hD hc hv hw).tsum_add (summable_Q hD hc hv hw')]
  exact tsum_congr fun gg => cmm2_add_right _ _ _ _

theorem Q_smul_left (D : Form N 2) (s : ℝ) (v w : Field ℤ (Lie N)) : Qp D (s • v) w = s * Qp D v w := by
  unfold Qp
  rw [← tsum_mul_left]
  exact tsum_congr fun gg => cmm2_smul_left _ _ _ _

theorem Q_smul_right (D : Form N 2) (s : ℝ) (v w : Field ℤ (Lie N)) : Qp D v (s • w) = s * Qp D v w := by
  unfold Qp
  rw [← tsum_mul_left]
  exact tsum_congr fun gg => cmm2_smul_right _ _ _ _

/-- A symmetric form gives a symmetric pairing. -/
theorem Q_symm {D : Form N 2} (hS : D.IsSymm) (v w : Field ℤ (Lie N)) : Qp D v w = Qp D w v := by
  unfold Qp
  rw [← (Equiv.prodComm (Link ℤ) (Link ℤ)).tsum_eq]
  refine tsum_congr fun gg => ?_
  have h := hS (Equiv.swap 0 1) ![gg.1, gg.2] ![w gg.1, v gg.2]
  have e1 : (![gg.1, gg.2] : Fin 2 → Link ℤ) ∘ Equiv.swap 0 1 = ![gg.2, gg.1] := by
    funext i; fin_cases i <;> rfl
  have e2 : (![w gg.1, v gg.2] : Fin 2 → Lie N) ∘ Equiv.swap 0 1 = ![v gg.2, w gg.1] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2] at h
  exact h

/-! ## The Ward identity at polynomial growth -/

/-- The shift of a link to its target. -/
def sigL : Link ℤ ≃ Link ℤ where
  toFun e := (e.1 + unit e.2, e.2)
  invFun e := (e.1 - unit e.2, e.2)
  left_inv e := by simp
  right_inv e := by simp

theorem growsPolyPt_link {Ψ : Pt ℤ → Lie N} (hΨ : GrowsPolyPt Ψ) :
    ∃ C : ℝ, ∃ q : ℕ, ∀ e : Link ℤ, ‖Ψ e.1‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q ∧
      ‖Ψ (sigL e).1‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  obtain ⟨C, q, h⟩ := hΨ
  refine ⟨|C| * 2 ^ q, q, fun e => ⟨?_, ?_⟩⟩
  · refine (h e.1).trans ?_
    have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    calc C * (1 + (pdist e.1 0 : ℝ)) ^ q ≤ |C| * (1 + pdist e.1 0) ^ q :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |C| * (1 + pdist e.1 0) ^ q * 1 := by ring
      _ ≤ |C| * (1 + pdist e.1 0) ^ q * 2 ^ q := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |C| * 2 ^ q * (1 + pdist e.1 0) ^ q := by ring
  · refine (h (sigL e).1).trans ?_
    have hd : (pdist (sigL e).1 0 : ℝ) ≤ pdist e.1 0 + 1 := by
      have h1 := YMFlow.Lib.Series.pdist_le_add (sigL e).1 e.1
      have h2 : pdist (sigL e).1 e.1 ≤ 1 := by
        unfold pdist
        refine Finset.sup_le fun i _ => ?_
        simp only [sigL, Equiv.coe_fn_mk, Pi.add_apply, CoordAbs.cabs, add_sub_cancel_left]
        unfold unit
        rw [Pi.single_apply]
        split_ifs <;> simp
      have : (pdist (sigL e).1 e.1 : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
    calc C * (1 + (pdist (sigL e).1 0 : ℝ)) ^ q ≤ |C| * (2 * (1 + pdist e.1 0)) ^ q := by
          refine mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (abs_nonneg _)
          linarith [(Nat.cast_nonneg (pdist e.1 0) : (0 : ℝ) ≤ _)]
      _ = |C| * 2 ^ q * (1 + pdist e.1 0) ^ q := by rw [mul_pow]; ring

/-- The coefficient of `Ψ(x)` after summation by parts. -/
def lamW (D : Form N 2) (g' : Link ℤ) (Y : Lie N) (x : Pt ℤ) (Z : Lie N) : ℝ :=
  ∑ i : Dir, (D ![(x - unit i, i), g'] ![Z, Y] - D ![(x, i), g'] ![Z, Y])

theorem summable_row_grad {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) (g' : Link ℤ) (Y : Lie N) :
    Summable (fun g : Link ℤ => D ![g, g'] ![Ψ (sigL g).1, Y]) ∧
      Summable (fun g : Link ℤ => D ![g, g'] ![Ψ g.1, Y]) := by
  obtain ⟨C, q, hC⟩ := growsPolyPt_link hΨ
  have hs := (summable_link_pow_exp hc q).mul_left (|M| * |C| * ‖Y‖)
  have key : ∀ g : Link ℤ, ∀ Z : Lie N, ‖Z‖ ≤ C * (1 + (pdist g.1 0 : ℝ)) ^ q →
      ‖D ![g, g'] ![Z, Y]‖ ≤ |M| * |C| * ‖Y‖ * ((1 + (pdist g.1 0 : ℝ)) ^ q * Real.exp (-(c * pdist g.1 0))) := by
    intro g Z hZ
    rw [Real.norm_eq_abs]
    refine (abs_cmm2_le _ _ _).trans ?_
    have h1 : ‖D ![g, g']‖ ≤ |M| * Real.exp (-(c * pdist g.1 0)) := by
      refine (hD g g').trans ?_
      refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (by positivity) (abs_nonneg _)
      have : (0 : ℝ) ≤ pdist g'.1 0 := Nat.cast_nonneg _
      nlinarith
    have h2 : ‖Z‖ ≤ |C| * (1 + (pdist g.1 0 : ℝ)) ^ q :=
      hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ‖D ![g, g']‖ * ‖Z‖ * ‖Y‖ ≤ (|M| * Real.exp (-(c * pdist g.1 0))) * (|C| * (1 + (pdist g.1 0 : ℝ)) ^ q) *
          ‖Y‖ := by gcongr
      _ = _ := by ring
  exact ⟨Summable.of_norm_bounded hs fun g => key g _ (hC g).2,
    Summable.of_norm_bounded hs fun g => key g _ (hC g).1⟩

/-- **Summation by parts**: `Σ_g D(g,g')[(∇Ψ)_g, Y] = Σ_x λ_x(Ψ(x))`. -/
theorem tsum_grad_eq {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) (g' : Link ℤ) (Y : Lie N) :
    ∑' g : Link ℤ, D ![g, g'] ![grad Ψ g, Y] = ∑' x : Pt ℤ, lamW D g' Y x (Ψ x) := by
  obtain ⟨h1, h2⟩ := summable_row_grad hD hc hΨ g' Y
  have hsplit : ∀ g : Link ℤ, D ![g, g'] ![grad Ψ g, Y] = D ![g, g'] ![Ψ (sigL g).1, Y] - D ![g, g'] ![Ψ g.1, Y] :=
    fun g => by
      have h := cmm2_add_left (D ![g, g']) (grad Ψ g) (Ψ g.1) Y
      have e : grad Ψ g + Ψ g.1 = Ψ (sigL g).1 := by
        show Ψ (sigL g).1 - Ψ g.1 + Ψ g.1 = _
        abel
      rw [e] at h
      linarith
  simp_rw [hsplit]
  rw [h1.tsum_sub h2]
  have hre : ∑' g : Link ℤ, D ![g, g'] ![Ψ (sigL g).1, Y] = ∑' h : Link ℤ, D ![sigL.symm h, g'] ![Ψ h.1, Y] := by
    rw [← sigL.tsum_eq (fun h => D ![sigL.symm h, g'] ![Ψ h.1, Y])]
    simp
  have h1' : Summable fun h : Link ℤ => D ![sigL.symm h, g'] ![Ψ h.1, Y] := by
    have hc : ((fun h : Link ℤ => D ![sigL.symm h, g'] ![Ψ h.1, Y]) ∘ sigL) =
        fun g => D ![g, g'] ![Ψ (sigL g).1, Y] := by
      funext g; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← sigL.summable_iff, hc]; exact h1
  rw [hre, ← h1'.tsum_sub h2]
  have hs3 := h1'.sub h2
  rw [hs3.tsum_prod' fun x => (hs3.comp_injective (Prod.mk_right_injective x))]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]
  rfl

/-- The pairing with the gradient of a finitely supported function is `evalFin`. -/
theorem evalFin_grad_single (D : Form N 2) (φ : Pt ℤ →₀ Lie N) (g' : Link ℤ) (Y : Lie N) :
    D.evalFin ![gradFin φ, Finsupp.single g' Y] = ∑' g : Link ℤ, D ![g, g'] ![grad (⇑φ) g, Y] := by
  classical
  unfold Form.evalFin
  have hsupp : ∀ g ∉ (gradFin φ).support, D ![g, g'] ![grad (⇑φ) g, Y] = 0 := by
    intro g hg
    rw [Finsupp.notMem_support_iff, gradFin_apply] at hg
    rw [hg]
    exact (D ![g, g']).map_coord_zero (0 : Fin 2) rfl
  rw [tsum_eq_sum hsupp]
  have hS : (Finsupp.single g' Y).support ⊆ {g'} := Finsupp.support_single_subset
  rw [Finset.sum_subset (s₁ := Fintype.piFinset fun i => (![gradFin φ, Finsupp.single g' Y] i).support)
    (s₂ := Fintype.piFinset ![(gradFin φ).support, {g'}])]
  · have himg : Fintype.piFinset ![(gradFin φ).support, {g'}] =
        (gradFin φ).support.image (fun g => ![g, g']) := by
      ext es
      simp only [Fintype.mem_piFinset, Finset.mem_image]
      constructor
      · intro h
        refine ⟨es 0, by simpa using h 0, ?_⟩
        funext i; fin_cases i
        · rfl
        · simpa [eq_comm] using h 1
      · rintro ⟨g, hg, rfl⟩ i
        fin_cases i
        · simpa using hg
        · simp
    rw [himg, Finset.sum_image (fun a _ b _ h => by simpa using congrFun h 0)]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    funext i; fin_cases i
    · simp [gradFin_apply]
    · simp
  · intro es hes
    simp only [Fintype.mem_piFinset] at hes ⊢
    intro i
    fin_cases i
    · simpa using hes 0
    · exact hS (by simpa using hes 1)
  · intro es _ hn
    obtain ⟨i, hi⟩ : ∃ i, es i ∉ (![gradFin φ, Finsupp.single g' Y] i).support := by
      by_contra h
      push Not at h
      exact hn (Fintype.mem_piFinset.2 h)
    exact (D es).map_coord_zero i (Finsupp.notMem_support_iff.1 hi)

theorem growsPolyPt_single (x : Pt ℤ) (Z : Lie N) : GrowsPolyPt (Pi.single x Z : Pt ℤ → Lie N) := by
  refine ⟨‖Z‖, 0, fun y => ?_⟩
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- **The Ward identity at polynomial growth.** -/
theorem tsum_grad_zero {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) (g' : Link ℤ) (Y : Lie N) :
    ∑' g : Link ℤ, D ![g, g'] ![grad Ψ g, Y] = 0 := by
  classical
  have hlam : ∀ x Z, lamW D g' Y x Z = 0 := by
    intro x Z
    have h := tsum_grad_eq hD hc (growsPolyPt_single x Z) g' Y
    rw [tsum_eq_single x (fun x' hx' => by
      unfold lamW
      simp only [Pi.single_apply, hx', if_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(D _).map_coord_zero (0 : Fin 2) rfl, (D _).map_coord_zero (0 : Fin 2) rfl, sub_zero])] at h
    simp only [Pi.single_eq_same] at h
    rw [← h]
    have hφ : (Pi.single x Z : Pt ℤ → Lie N) = ⇑(Finsupp.single x Z) := by
      funext y; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    rw [hφ, ← evalFin_grad_single]
    exact hW _ _
  rw [tsum_grad_eq hD hc hΨ g' Y]
  simp [hlam]

theorem growsPoly_grad {Ψ : Pt ℤ → Lie N} (hΨ : GrowsPolyPt Ψ) : GrowsPoly (grad Ψ) := by
  obtain ⟨C, q, hC⟩ := growsPolyPt_link hΨ
  refine ⟨2 * C, q, fun e => ?_⟩
  calc ‖grad Ψ e‖ ≤ ‖Ψ (sigL e).1‖ + ‖Ψ e.1‖ := norm_sub_le _ _
    _ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q + C * (1 + (pdist e.1 0 : ℝ)) ^ q := add_le_add (hC e).2 (hC e).1
    _ = 2 * C * (1 + (pdist e.1 0 : ℝ)) ^ q := by ring

/-- **`Q(∇Ψ, w) = 0`** for `Ψ` and `w` of polynomial growth. -/
theorem Q_grad_left {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) {w : Field ℤ (Lie N)} (hw : GrowsPoly w) : Qp D (grad Ψ) w = 0 := by
  have hs := summable_Q hD hc (growsPoly_grad hΨ) hw
  have e : Qp D (grad Ψ) w = ∑' gg : Link ℤ × Link ℤ, D ![gg.2, gg.1] ![grad Ψ gg.2, w gg.1] :=
    ((Equiv.prodComm (Link ℤ) (Link ℤ)).tsum_eq (fun gg => D ![gg.1, gg.2] ![grad Ψ gg.1, w gg.2])).symm
  have hs' : Summable fun gg : Link ℤ × Link ℤ => D ![gg.2, gg.1] ![grad Ψ gg.2, w gg.1] :=
    (Equiv.prodComm (Link ℤ) (Link ℤ)).summable_iff.2 hs
  rw [e, hs'.tsum_prod' fun g' => hs'.comp_injective (Prod.mk_right_injective g')]
  refine (tsum_congr fun g' => ?_).trans tsum_zero
  exact tsum_grad_zero hD hc hW hΨ g' (w g')

theorem Q_grad_right {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) (hS : D.IsSymm)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) {v : Field ℤ (Lie N)} (hv : GrowsPoly v) : Qp D v (grad Ψ) = 0 := by
  rw [Q_symm hS]; exact Q_grad_left hD hc hW hΨ hv

/-- **`Q(s(v + ∇Ψ), s(v + ∇Ψ)) = s² Q(v, v)`**. -/
theorem Q_gauge {D : Form N 2} {c M : ℝ} (hD : Dec2 D c M) (hc : 0 < c) (hS : D.IsSymm)
    (hW : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), D.evalFin ![gradFin φ, A] = 0) {Ψ : Pt ℤ → Lie N}
    (hΨ : GrowsPolyPt Ψ) {v : Field ℤ (Lie N)} (hv : GrowsPoly v) (s : ℝ) :
    Qp D (s • (v + grad Ψ)) (s • (v + grad Ψ)) = s ^ 2 * Qp D v v := by
  have hg := growsPoly_grad hΨ
  rw [Q_smul_left, Q_smul_right, Q_add_left hD hc hv hg (growsPoly_add hv hg),
    Q_add_right hD hc hv hv hg, Q_add_right hD hc hg hv hg, Q_grad_left hD hc hW hΨ hv,
    Q_grad_left hD hc hW hΨ hg, Q_grad_right hD hc hS hW hΨ hv]
  ring

end YMFlow.M2.Proofs.FixedField.P1
