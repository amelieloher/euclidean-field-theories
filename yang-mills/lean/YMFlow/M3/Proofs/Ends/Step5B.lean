module

public import YMFlow.M3.Proofs.Ends.Step5

/-!
# l.ends, helper: Step 5, the applications of l.twovertices (B:628-645)

Each of the terms `tA`, `tA'` (both cancellations), `tB`, `tB'`, `tE`, `tE'` (one cancellation) and the remainder gives an error `O(R⁻¹(1 + log R)^C)`; hence
so does the weight (`wei_gd`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {χ : ℝ → ℝ} {X : Lie N} {V : (Fin 3 → JLab N) → T3} {L : (Fin 2 → JLab N) → T3}
  {ι : Link ℤ → JLink} {dR : SiteData (Link ℤ)} {rT : STyp → Prop} {F : ℝ → TKer N (Link ℤ) (Link ℤ)}

theorem w9_isv (h : S5 b X V L ι dR rT F) : IsVertex b X (k := 6) fun _ => w9 V L :=
  VOk.isVertex_const (k := 6) h.hb ((VOk.ofLinks X (V := fun (_ : Unit) c n => v9 V L c n) h.hb (v9_vok (sok_jointLink h.hb) h.hV h.hL h.rV h.rL)).reindex fun _ => ())

theorem smd_ne {R : ℝ} {n : Fin 3} {w : (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {p : (Fin 9 → JSlot N) × (Fin 9 → JSlot N)}
    (h : twoVertexSummand (k₁ := 6) (k₂ := 6) b (w9 V L) (w9 V L) (fun _ => lnK b X ι dR F R) w n p ≠ 0) : w p.1 p.2 ≠ 0 := fun q => h (by
  show (if _ then w p.1 p.2 * _ else 0) = 0
  rw [q, zero_mul, ite_self])

theorem mx0 (c₁ c₂ : Fin 9 → JSlot N) : 0 ≤ max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂) := (cfgDist_nonneg c₁).trans (le_max_left _ _)

/-- (i): the weights of the third order. -/
theorem gd_three (T : TwoVertices.Stmt N) (h : S5 b X V L ι dR rT F) {w : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ R, 2 ≤ R → ∀ c₁ c₂, |w R c₁ c₂| ≤ C * R⁻¹ ^ 3 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂)) ^ (8 : ℝ))
    (hsu : ∀ R c₁ c₂, 2 ≤ R → w R c₁ c₂ ≠ 0 → R - 8 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂)) ≤ enorm4 (yy b c₁ c₂) ∧
      enorm4 (yy b c₁ c₂) ≤ 2 * R + 8 * (1 + max (cfgDist (k := 8) b c₁) (cfgDist (k := 8) b c₂))) : Gd b X V L ι dR F w := by
  obtain ⟨s, -, -, b1, -⟩ := T b h.hb X h.hX 6 6 (fun _ => w9 V L) (fun _ => w9 V L) (w9_isv h) (w9_isv h) (fun _ => lnK b X ι dR F) (fun _ R => R⁻¹ ^ 2)
    (fun R => C * R⁻¹ ^ 3) w 8 (fun R hR => by positivity) (fun _ => lnK_size h.hb h.ret h.lin) (fun R c₁ c₂ hR => hw R hR c₁ c₂)
    (fun R n c₁ c₂ hR hn => hsu R c₁ c₂ hR (smd_ne hn))
  exact ⟨fun R hR => (s R hR 2).of_abs, to_err (g := fun _ => 1) hC (fun R _ => one_mul _) b1⟩

/-- (ii): the weights of the second order with the cancellation at the first vertex. -/
theorem gd_two (T : TwoVertices.Stmt N) (h : S5 b X V L ι dR rT F) {w : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {p : (Fin 9 → JSlot N) → ℝ} {w' : ℝ → Pt ℤ → (Fin 9 → JSlot N) → ℝ}
    (hw : ∀ R c₁ c₂, w R c₁ c₂ = p c₁ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₂)
    (hp : ∀ c, |p c| ≤ (1 + cfgDist (k := 8) b c) ^ 2) (hw' : ∀ R y c, 2 ≤ R → |w' R y c| ≤ C * R⁻¹ ^ 2 * (1 + cfgDist (k := 8) b c) ^ 2)
    (hc : ∀ v, cellSum0 (k := 6) b (w9 V L) p v = 0)
    (hsu : ∀ R c₁ c₂, 2 ≤ R → w R c₁ c₂ ≠ 0 → R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R) : Gd b X V L ι dR F w := by
  have d0 : ∀ c : Fin 9 → JSlot N, 1 ≤ 1 + cfgDist (k := 8) b c := fun c => by linarith [cfgDist_nonneg (b := b) c]
  have up : ∀ c : Fin 9 → JSlot N, (1 + cfgDist (k := 8) b c) ^ 2 ≤ (1 + cfgDist (k := 8) b c) ^ (8 : ℝ) := fun c => by
    rw [pw8]; exact pow_le_pow_right₀ (d0 c) (by norm_num)
  obtain ⟨s, -, -, -, b2, -⟩ := T b h.hb X h.hX 6 6 (fun _ => w9 V L) (fun _ => w9 V L) (w9_isv h) (w9_isv h) (fun _ => lnK b X ι dR F) (fun _ R => R⁻¹ ^ 2)
    (fun R => C * R⁻¹ ^ 2) w 8 (fun R hR => by positivity) (fun _ => lnK_size h.hb h.ret h.lin)
    (fun R c₁ c₂ hR => by rw [hw]; exact prod_wt (by norm_num) (cfgDist_nonneg _) (cfgDist_nonneg _) (by positivity) (hp c₁) (hw' R _ c₂ hR))
    (fun R n c₁ c₂ hR hn => supp_of (mx0 c₁ c₂) (hsu R c₁ c₂ hR (smd_ne hn)))
  exact ⟨fun R hR => (s R hR 2).of_abs, to_err (g := fun R => R⁻¹) hC (fun R _ => by ring)
    (b2 (fun _ => p) w' (fun _ => fL b X) hw (fun _ c _ => (hp c).trans (up c)) (fun R y c hR => (hw' R y c hR).trans (mul_le_mul_of_nonneg_left (up c) (by positivity)))
      (fun _ o τ α β => fL_size o τ α β) (fun _ => lnK_lead h.ret h.lin) fun _ _ v => hc v)⟩

/-- (ii) with the vertices exchanged. -/
theorem gd_two' (T : TwoVertices.Stmt N) (h : S5 b X V L ι dR rT F) {w : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {p : (Fin 9 → JSlot N) → ℝ} {w' : ℝ → Pt ℤ → (Fin 9 → JSlot N) → ℝ}
    (hw : ∀ R c₁ c₂, w R c₁ c₂ = p c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₁) (hi : ShiftInv b p)
    (hp : ∀ c, |p c| ≤ (1 + cfgDist (k := 8) b c) ^ 2) (hw' : ∀ R y c, 2 ≤ R → |w' R y c| ≤ C * R⁻¹ ^ 2 * (1 + cfgDist (k := 8) b c) ^ 2)
    (hc : ∀ v, cellSum0 (k := 6) b (w9 V L) p v = 0)
    (hsu : ∀ R c₁ c₂, 2 ≤ R → w R c₁ c₂ ≠ 0 → R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R) : Gd b X V L ι dR F w := by
  have d0 : ∀ c : Fin 9 → JSlot N, 1 ≤ 1 + cfgDist (k := 8) b c := fun c => by linarith [cfgDist_nonneg (b := b) c]
  have up : ∀ c : Fin 9 → JSlot N, (1 + cfgDist (k := 8) b c) ^ 2 ≤ (1 + cfgDist (k := 8) b c) ^ (8 : ℝ) := fun c => by
    rw [pw8]; exact pow_le_pow_right₀ (d0 c) (by norm_num)
  obtain ⟨s, -, -, -, -, b3, -⟩ := T b h.hb X h.hX 6 6 (fun _ => w9 V L) (fun _ => w9 V L) (w9_isv h) (w9_isv h) (fun _ => lnK b X ι dR F) (fun _ R => R⁻¹ ^ 2)
    (fun R => C * R⁻¹ ^ 2) w 8 (fun R hR => by positivity) (fun _ => lnK_size h.hb h.ret h.lin)
    (fun R c₁ c₂ hR => by
      rw [hw, max_comm]; exact prod_wt (by norm_num) (cfgDist_nonneg _) (cfgDist_nonneg _) (by positivity) (hp c₂) (hw' R _ c₁ hR))
    (fun R n c₁ c₂ hR hn => supp_of (mx0 c₁ c₂) (hsu R c₁ c₂ hR (smd_ne hn)))
  exact ⟨fun R hR => (s R hR 2).of_abs, to_err (g := fun R => R⁻¹) hC (fun R _ => by ring)
    (b3 (fun _ => p) w' (fun _ => fR b X) hw (fun _ _ => hi) (fun _ c _ => (hp c).trans (up c))
      (fun R y c hR => (hw' R y c hR).trans (mul_le_mul_of_nonneg_left (up c) (by positivity)))
      (fun _ o τ α β => fR_size o τ α β) (fun _ => lnK_leadR h.ret h.lin) fun _ _ v => hc v)⟩

/-- (iii): the weights of the first order with the cancellations at both vertices. -/
theorem gd_one (T : TwoVertices.Stmt N) (h : S5 b X V L ι dR rT F) {w : ℝ → (Fin 9 → JSlot N) → (Fin 9 → JSlot N) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {p₁ p₂ : (Fin 9 → JSlot N) → ℝ} {w' : ℝ → Pt ℤ → ℝ}
    (hw : ∀ R c₁ c₂, w R c₁ c₂ = p₁ c₁ * p₂ c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) (hi : ShiftInv b p₂)
    (hp₁ : ∀ c, |p₁ c| ≤ (1 + cfgDist (k := 8) b c) ^ 2) (hp₂ : ∀ c, |p₂ c| ≤ (1 + cfgDist (k := 8) b c) ^ 2) (hw' : ∀ R y, 2 ≤ R → |w' R y| ≤ C * R⁻¹)
    (hc₁ : ∀ v, cellSum0 (k := 6) b (w9 V L) p₁ v = 0) (hc₂ : ∀ v, cellSum0 (k := 6) b (w9 V L) p₂ v = 0)
    (hsu : ∀ R c₁ c₂, 2 ≤ R → w R c₁ c₂ ≠ 0 → R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R) : Gd b X V L ι dR F w := by
  have d0 : ∀ c : Fin 9 → JSlot N, 1 ≤ 1 + cfgDist (k := 8) b c := fun c => by linarith [cfgDist_nonneg (b := b) c]
  have up : ∀ c : Fin 9 → JSlot N, (1 + cfgDist (k := 8) b c) ^ 2 ≤ (1 + cfgDist (k := 8) b c) ^ (8 : ℝ) := fun c => by
    rw [pw8]; exact pow_le_pow_right₀ (d0 c) (by norm_num)
  obtain ⟨s, -, -, -, -, -, b4⟩ := T b h.hb X h.hX 6 6 (fun _ => w9 V L) (fun _ => w9 V L) (w9_isv h) (w9_isv h) (fun _ => lnK b X ι dR F) (fun _ R => R⁻¹ ^ 2)
    (fun R => C * R⁻¹) w 8 (fun R hR => by positivity) (fun _ => lnK_size h.hb h.ret h.lin)
    (fun R c₁ c₂ hR => by
      rw [hw, mul_assoc]
      refine prod_wt (m := 2) (n := 2) (by norm_num) (cfgDist_nonneg _) (cfgDist_nonneg _) (by positivity) (hp₁ c₁) ?_
      rw [mul_comm, abs_mul]
      exact mul_le_mul (hw' R _ hR) (hp₂ c₂) (abs_nonneg _) (by positivity))
    (fun R n c₁ c₂ hR hn => supp_of (mx0 c₁ c₂) (hsu R c₁ c₂ hR (smd_ne hn)))
  exact ⟨fun R hR => (s R hR 2).of_abs, to_err (g := fun R => R⁻¹ ^ 2) hC (fun R _ => by ring)
    (b4 (fun _ => p₁) (fun _ => p₂) w' (fun _ => fLL X) hw (fun _ _ => hi) (fun _ c _ => (hp₁ c).trans (up c)) (fun _ c _ => (hp₂ c).trans (up c)) hw'
      (fun _ o o' α β => f2_size X o o' α β) (fun _ => lnK_lead2 h.ret h.lin) (fun _ _ v => hc₁ v) fun _ _ v => hc₂ v)⟩

/-! ## The weight -/

theorem dm2 (k : Dir) (c : Fin 9 → JSlot N) : |dc9 c * mo9 b k c| ≤ (1 + cfgDist (k := 8) b c) ^ 2 := by
  have d0 := cfgDist_nonneg (b := b) c
  rw [abs_mul]
  refine (mul_le_mul (dc9_abs c) (mo_k c k) (abs_nonneg _) zero_le_one).trans ?_
  nlinarith

theorem d12 (c : Fin 9 → JSlot N) : |dc9 c| ≤ (1 + cfgDist (k := 8) b c) ^ 2 :=
  (dc9_abs c).trans (one_le_pow₀ (by linarith [cfgDist_nonneg (b := b) c]))

/-- **The weight of Step 5 gives an error.** -/
theorem wei_gd (T : TwoVertices.Stmt N) (hχ : IsCutoff χ) (h : S5 b X V L ι dR rT F) : Gd b X V L ι dR F (wei b χ) := by
  obtain ⟨C, hC, hj⟩ := jets_le hχ
  obtain ⟨C', hC', hr⟩ := rem_le (N := N) (b := b) hχ
  have c1 : ∀ v, cellSum0 (k := 6) b (w9 V L) dc9 v = 0 := fun v => cell_one h.hb h.hV h.hL h.rep v (h.c0 v)
  have cm : ∀ k v, cellSum0 (k := 6) b (w9 V L) (fun c => dc9 c * mo9 b k c) v = 0 := fun k v => cell_mom h.hb h.hV h.hL h.rep v k
  have im : ∀ k, ShiftInv b fun c : Fin 9 → JSlot N => dc9 c * mo9 b k c := fun k u c =>
    congrArg₂ (· * ·) (dc9_shift u c) (mo9_shift h.hb k u c)
  have s1 : ∀ {R k} {c₁ c₂ : Fin 9 → JSlot N}, j1 χ R k (yy b c₁ c₂) ≠ 0 → R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R := fun q => (j1_supp hχ q).2
  have s2 : ∀ {R k l} {c₁ c₂ : Fin 9 → JSlot N}, j2 χ R k l (yy b c₁ c₂) ≠ 0 → R ≤ enorm4 (yy b c₁ c₂) ∧ enorm4 (yy b c₁ c₂) ≤ 2 * R := fun q => (j2_supp hχ q).2
  have jq : ∀ R k l (y : Pt ℤ) (a d : ℝ), 2 ≤ R → |a| ≤ 4 * d → |j2 χ R k l (ptR y) * a| ≤ 4 * C * R⁻¹ ^ 2 * d := fun R k l y a d hR ha => by
    rw [abs_mul]
    calc _ ≤ C * R⁻¹ ^ 2 * (4 * d) := mul_le_mul ((hj R hR _).2 k l) ha (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have gA : ∀ k, Gd b X V L ι dR F (tA b χ k) := fun k => gd_one T h hC (w' := fun R y => j1 χ R k (ptR y)) (fun R c₁ c₂ => rfl) dc9_shift (dm2 k) d12
    (fun R y hR => (hj R hR _).1 k) (cm k) c1 fun R c₁ c₂ _ hn => s1 (right_ne_zero_of_mul hn)
  have gA' : ∀ k, Gd b X V L ι dR F (tA' b χ k) := fun k => gd_one T h hC (w' := fun R y => -j1 χ R k (ptR y)) (fun R c₁ c₂ => rfl) (im k) d12 (dm2 k)
    (fun R y hR => by rw [abs_neg]; exact (hj R hR _).1 k) c1 (cm k) fun R c₁ c₂ _ hn => s1 (neg_ne_zero.1 (right_ne_zero_of_mul hn))
  have C4 : 0 ≤ 4 * C := by positivity
  have gB : ∀ k l, Gd b X V L ι dR F (tB b χ k l) := fun k l => gd_two T h C4 (w' := fun R y c => j2 χ R k l (ptR y) * (dc9 c * q1 b k c)) (fun R c₁ c₂ => rfl) (dm2 l)
    (fun R y c hR => jq R k l y _ _ hR (dq1_le k c)) (cm l) fun R c₁ c₂ _ hn => s2 (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have gB' : ∀ k l, Gd b X V L ι dR F (tB' b χ k l) := fun k l => gd_two T h C4 (w' := fun R y c => j2 χ R k l (ptR y) * (dc9 c * q2 b k l c)) (fun R c₁ c₂ => rfl) d12
    (fun R y c hR => jq R k l y _ _ hR (dq2_le k l c)) c1 fun R c₁ c₂ _ hn => s2 (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have gE : ∀ k l, Gd b X V L ι dR F (tE b χ k l) := fun k l => gd_two' T h C4 (w' := fun R y c => j2 χ R k l (ptR y) * (dc9 c * q1 b k c)) (fun R c₁ c₂ => rfl) (im l) (dm2 l)
    (fun R y c hR => jq R k l y _ _ hR (dq1_le k c)) (cm l) fun R c₁ c₂ _ hn => s2 (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have gE' : ∀ k l, Gd b X V L ι dR F (tE' b χ k l) := fun k l => gd_two' T h C4 (w' := fun R y c => j2 χ R k l (ptR y) * (dc9 c * q2 b k l c)) (fun R c₁ c₂ => rfl) dc9_shift d12
    (fun R y c hR => jq R k l y _ _ hR (dq2_le k l c)) c1 fun R c₁ c₂ _ hn => s2 (left_ne_zero_of_mul (right_ne_zero_of_mul hn))
  have gT : Gd b X V L ι dR F (tay b χ) := (Gd.sum _ fun k => (gA k).add (gA' k)).add
    (Gd.sum _ fun k => Gd.sum _ fun l => ((gB k l).add (gB' k l)).add ((gE k l).add (gE' k l)))
  have gr : Gd b X V L ι dR F (rem b χ) := gd_three T h hC' (fun R hR c₁ c₂ => (hr R hR c₁ c₂).trans (by
    rw [pw8]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [mx0 (b := b) c₁ c₂]) (by norm_num)) (by positivity))) fun R c₁ c₂ _ hn => rem_supp hχ hn
  have e : wei (N := N) b χ = fun R c₁ c₂ => tay b χ R c₁ c₂ + rem b χ R c₁ c₂ := by funext R c₁ c₂; unfold rem; ring
  rw [e]
  exact gT.add gr

end YMFlow.M3.Proofs.Ends
