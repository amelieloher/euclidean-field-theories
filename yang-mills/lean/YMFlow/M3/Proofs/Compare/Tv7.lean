module

public import YMFlow.M3.Proofs.Compare.Ext7
public import YMFlow.M3.Proofs.Compare.Cub1
public import YMFlow.M3.Proofs.Compare.Func

/-!
# l.compare: part (i) of l.twovertices for a line composed with two kernels

`sm_kap`: the sums of the composed line converge absolutely. `tv7_i`: the graph with the composed line `kap θ J₁ J₂ m` is at most
`C Ψ S₁ S_m S₂ R⁸ (1 + log R)^C` for a weight `θ` of the size `Ψ` supported in the annulus, up to the spreads of the vertices (`ThOk`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- Two kernels in a row decay in the spread of the three sites. -/
theorem du_chain (hb : 0 < b) {X : Lie N} {J₁ J₂ : (Fin 2 → JSlot N) → T3} (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂) :
    DU (jointSiteSites b) (fun _ : Unit => 1) fun _ (s : Fin 3 → JSlot N) => J₁ ![s 0, s 1] * J₂ ![s 1, s 2] := by
  obtain ⟨c₁, hc₁, C₁, hC₁, K₁, h₁⟩ := ed_of_vok hb h₁
  obtain ⟨c₂, hc₂, C₂, hC₂, K₂, h₂⟩ := ed_of_vok hb h₂
  set c := min c₁ c₂ with hcd
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c / 9, by positivity, C₁ * C₂, by positivity, K₁ + K₂, fun _ s => (n3_mul_le _ _).trans ?_⟩
  set d₁ := enorm4 ((jointSiteSites b).pos (s 0).1 - (jointSiteSites b).pos (s 1).1)
  set d₂ := enorm4 ((jointSiteSites b).pos (s 1).1 - (jointSiteSites b).pos (s 2).1)
  have p1 : 0 ≤ d₁ := YMFlow.Lib.Misc.enorm4_nonneg _
  have p2 : 0 ≤ d₂ := YMFlow.Lib.Misc.enorm4_nonneg _
  have hw : ∀ r, wJ b (s r) ≤ 1 + wt (jointSiteSites b) s := fun r => by
    show 1 + enorm4 _ ≤ _; linarith [le_wt (jointSiteSites b) s r]
  have hw0 : ∀ r, 0 ≤ wJ b (s r) := fun r => zero_le_one.trans (wS_one_le _ _)
  have hW : 0 ≤ 1 + wt (jointSiteSites b) s := by linarith [wt_nonneg (jointSiteSites b) s]
  have hd : dia (jointSiteSites b) s ≤ 9 * (d₁ + d₂) := by
    have t := enorm4_tri ((jointSiteSites b).pos (s 0).1) ((jointSiteSites b).pos (s 1).1) ((jointSiteSites b).pos (s 2).1)
    have sy := fun x y : Dir → ℝ => YMFlow.Lib.Misc.enorm4_sub_comm x y
    have h := dia_le (jointSiteSites b) s (D := d₁ + d₂) fun x y => by
      fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sub_self, YMFlow.Lib.Misc.enorm4_zero]
      · linarith
      · exact le_add_of_nonneg_right p2
      · exact t
      · rw [sy]; exact le_add_of_nonneg_right p2
      · linarith
      · exact le_add_of_nonneg_left p1
      · rw [sy]; exact t
      · rw [sy]; exact le_add_of_nonneg_left p1
      · linarith
    rw [Fintype.card_fin] at h
    exact h.trans (le_of_eq (by norm_num))
  have hexp : Real.exp (-(c₁ * d₁)) * Real.exp (-(c₂ * d₂)) ≤ Real.exp (-(c / 9 * dia (jointSiteSites b) s)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) p1
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) p2
    nlinarith
  calc n3 (J₁ ![s 0, s 1]) * n3 (J₂ ![s 1, s 2])
      ≤ (C₁ * (1 + wt (jointSiteSites b) s) ^ K₁ * Real.exp (-(c₁ * d₁))) * (C₂ * (1 + wt (jointSiteSites b) s) ^ K₂ * Real.exp (-(c₂ * d₂))) :=
        mul_le_mul ((h₁ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw0 _) (hw _) _) hC₁)
          (Real.exp_pos _).le)) ((h₂ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw0 _) (hw _) _) hC₂)
          (Real.exp_pos _).le)) (n3_nonneg _) (by positivity)
    _ = C₁ * C₂ * 1 * (1 + wt (jointSiteSites b) s) ^ (K₁ + K₂) * (Real.exp (-(c₁ * d₁)) * Real.exp (-(c₂ * d₂))) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **The sums of the composed line converge absolutely.** -/
theorem sm_kap (hb : 0 < b) {X : Lie N} {J₁ J₂ : (Fin 2 → JSlot N) → T3} (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂) {m : TKer N JSite JSite}
    (hm : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m) {th : JSite → JSite → JSite → JSite → ℝ} {B : ℝ}
    (hB : ∀ e x y z, |th e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x))) (e z : JSlot N) :
    Sm fun q : JSlot N × JSlot N => th e.1 q.1.1 q.2.1 z.1 • (J₁ ![e, q.1] * J₂ ![q.1, q.2] * lin m ![q.2, z]) := by
  classical
  obtain ⟨C, hC, K, hP⟩ := pg_line (ι := Fin 2) hm (fun _ => zero_le_one) 0 1
  have hB0 : 0 ≤ B := by
    have h0 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos e.1 - (jointSiteSites b).pos e.1)
    by_contra h
    push Not at h
    have := (abs_nonneg _).trans (hB e.1 e.1 e.1 e.1)
    nlinarith
  set W := 1 + enorm4 ((jointSiteSites b).pos z.1)
  have hW : 1 ≤ W := by simp only [W]; linarith [YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos z.1)]
  have h3 : PG (jointSiteSites b) (fun _ : Unit => 1) fun _ (s : Fin 3 → JSlot N) => th (s 0).1 (s 1).1 (s 2).1 z.1 • lin m ![s 2, z] := by
    refine ⟨B * 2 * (C * W ^ K), by positivity, 1 + K, fun _ s => ?_⟩
    have hw := wt_nonneg (jointSiteSites b) s
    rw [n3_smul, mul_one, pow_add, pow_one]
    have a1 : |th (s 0).1 (s 1).1 (s 2).1 z.1| ≤ B * 2 * (1 + wt (jointSiteSites b) s) := by
      refine (hB _ _ _ _).trans ?_
      have := enorm4_sub_le ((jointSiteSites b).pos (s 0).1) ((jointSiteSites b).pos (s 1).1)
      have := le_wt (jointSiteSites b) s 0
      have := le_wt (jointSiteSites b) s 1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hB0
    have a2 : n3 (lin m ![s 2, z]) ≤ C * W ^ K * (1 + wt (jointSiteSites b) s) ^ K := by
      have h := hP () ![s 2, z]
      simp only [mul_one] at h
      refine h.trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [wt_nonneg (jointSiteSites b) ![s 2, z]]) ?_ K) hC
      have e1 : wt (jointSiteSites b) ![s 2, z] = enorm4 ((jointSiteSites b).pos (s 2).1) + enorm4 ((jointSiteSites b).pos z.1) := by
        rw [wt, Fin.sum_univ_two]; rfl
      rw [e1]
      have := le_wt (jointSiteSites b) s 2
      simp only [W] at hW ⊢
      nlinarith [YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos z.1)]
    calc _ ≤ (B * 2 * (1 + wt (jointSiteSites b) s)) * (C * W ^ K * (1 + wt (jointSiteSites b) s) ^ K) :=
          mul_le_mul a1 a2 (n3_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨A, -, h4⟩ := ((du_chain hb h₁ h₂).mul h3 fun _ => zero_le_one).sm (sok_jointSite hb) (finCell_jointSite hb)
    (fun _ => by norm_num) 0 (q := fun x => x = e.1) (B := enorm4 ((jointSiteSites b).pos e.1)) fun x hx => by rw [hx]
  have hi : Function.Injective fun q : JSlot N × JSlot N => (![e, q.1, q.2] : Fin 3 → JSlot N) := fun q q' h =>
    Prod.ext (congrFun h 1) (congrFun h 2)
  refine Eq.mp (congrArg Sm (funext fun q => ?_)) ((h4 ()).1.comp_inj hi)
  refine (if_pos rfl).trans ?_
  exact mul_smul_comm _ _ _

/-- A weight of the size `Ψ` near the annulus: at sites `e`, `x`, `y` at a distance `δ` from a point and `z` at a distance `δ` from another one,
`v` the difference of the points. -/
@[expose] def ThOk (b : ℕ) (Ψ : ℝ → ℝ) (C₀ : ℝ) (th : ℝ → JSite → JSite → JSite → JSite → ℝ) : Prop :=
  ∀ R, 2 ≤ R → ∀ (e x y z : JSite) (v : Dir → ℝ) (δ : ℝ), 0 ≤ δ →
    enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos z - v) ≤ 2 * δ →
    enorm4 ((jointSiteSites b).pos x - (jointSiteSites b).pos z - v) ≤ 2 * δ →
    enorm4 ((jointSiteSites b).pos y - (jointSiteSites b).pos z - v) ≤ 2 * δ →
    |th R e x y z| ≤ Ψ R * (1 + δ) ^ C₀ ∧ (th R e x y z ≠ 0 → R - C₀ * (1 + δ) ≤ enorm4 v ∧ enorm4 v ≤ 2 * R + C₀ * (1 + δ))

theorem ThOk.cfg {Ψ : ℝ → ℝ} {C₀ : ℝ} {th : ℝ → JSite → JSite → JSite → JSite → ℝ} (h : ThOk b Ψ C₀ th) {R : ℝ} (hR : 2 ≤ R)
    (c : Fin (4 + 3) → JSlot N) (d : Fin (0 + 3) → JSlot N) :
    |th R (c 3).1 (c 5).1 (c 1).1 (d 1).1| ≤ Ψ R * (1 + max (cfgDist b c) (cfgDist b d)) ^ C₀ ∧
      (th R (c 3).1 (c 5).1 (c 1).1 (d 1).1 ≠ 0 → R - C₀ * (1 + max (cfgDist b c) (cfgDist b d)) ≤ enorm4 (cdx b c d) ∧
        enorm4 (cdx b c d) ≤ 2 * R + C₀ * (1 + max (cfgDist b c) (cfgDist b d))) :=
  h R hR _ _ _ _ _ _ ((cfgDist_nonneg c).trans (le_max_left _ _)) (near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge c 3) (YMFlow.Lib.LatticeSym.cfgDist_ge d 1))
    (near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge c 5) (YMFlow.Lib.LatticeSym.cfgDist_ge d 1)) (near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge c 1) (YMFlow.Lib.LatticeSym.cfgDist_ge d 1))

theorem Fg_supp {V : (Fin 3 → JSlot N) → T3} {V' : (Fin 3 → JSlot N) → T3} {J₁ J₂ : (Fin 2 → JSlot N) → T3}
    {th : JSite → JSite → JSite → JSite → ℝ} {L₀ L₁ L₂ : TKer N JSite JSite} {n : Fin 3} {c : Fin (4 + 3) → JSlot N} {d : Fin (0 + 3) → JSlot N}
    (h : twoVertexSummand b (fun c j => W7 V J₁ J₂ c j) (fun c j => sw V' c j) ![L₀, L₁, L₂] (w7 th) n (c, d) ≠ 0) :
    th (c 3).1 (c 5).1 (c 1).1 (d 1).1 ≠ 0 := fun h0 => h (by
  rw [tvs_at]; unfold Fg w7
  simp only [h0, mul_zero, zero_smul, ite_self]; rfl)

/-- **Part (i) of l.twovertices for a composed line.** -/
theorem tv7_i (hTV : TwoVertices.Stmt N) (hb : 1 ≤ b) {X : Lie N} (hX : ‖X‖ = 1) {V V' : (Fin 3 → JSlot N) → T3}
    {J₁ J₂ : (Fin 2 → JSlot N) → T3} (hV : VOk X (jointSiteSites b) fun _ : Unit => V) (hV' : VOk X (jointSiteSites b) fun _ : Unit => V')
    (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁) (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂)
    {L₁ m L₂ : ℝ → TKer N JSite JSite} {S₁ S₀ S₂ : ℝ → ℝ}
    (hL₁ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₁ S₁)
    (hm : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) m S₀)
    (hL₂ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₂ S₂)
    (hkg : ∀ R, 2 ≤ R → KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m R)
    {Ψ : ℝ → ℝ} (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R) {C₀ : ℝ} {th : ℝ → JSite → JSite → JSite → JSite → ℝ} (hth : ThOk b Ψ C₀ th)
    (hB : ∀ R, 2 ≤ R → ∃ B, ∀ e x y z, |th R e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x))) :
    (∀ R, 2 ≤ R → SmC b (.inl 1) w1 (T2 V V' (kap (th R) J₁ J₂ (m R)) (L₁ R) (L₂ R))) ∧
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |CG b (.inl 1) w1 (T2 V V' (kap (th R) J₁ J₂ (m R)) (L₁ R) (L₂ R)) 2| ≤
      C * Ψ R * S₁ R * S₀ R * S₂ R * R ^ 8 * (1 + Real.log R) ^ C := by
  have hb0 : 0 < b := hb
  have eL : ∀ R, (fun a => (![L₁, m, L₂] : Fin 3 → ℝ → TKer N JSite JSite) a R) = ![L₁ R, m R, L₂ R] :=
    fun R => funext fun a => by fin_cases a <;> rfl
  obtain ⟨h1, -, -, ⟨C, hC⟩, -⟩ := hTV b hb X hX 4 0 (fun _ c j => W7 V J₁ J₂ c j) (fun _ c j => sw V' c j)
    (VOk.isVertex_const hb0 (vok_W7 hb0 hV h₁ h₂)) (VOk.isVertex_const hb0 (vok_sw hV')) ![L₁, m, L₂] ![S₁, S₀, S₂] Ψ
    (fun R => w7 (th R)) C₀ hΨ (fun a => by fin_cases a; exacts [hL₁, hm, hL₂]) (fun R c d hR => by
      refine le_trans ?_ (hth.cfg hR c d).1
      unfold w7
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (dl_abs c)) (fun R n c d hR h => by
      rw [eL] at h
      exact (hth.cfg hR c d).2 (Fg_supp h))
  have hF : ∀ R, 2 ≤ R → Sm (Fg b (W7 V J₁ J₂) (sw V') (w7 (th R)) (L₁ R) (m R) (L₂ R)) := fun R hR =>
    sm_Fg fun n => by have := h1 R hR n; rwa [eL R] at this
  have hE := fun R hR => ext7 (V := V) (V' := V') (hF R hR) fun e z => by
    obtain ⟨B, hB⟩ := hB R hR
    exact sm_kap hb0 h₁ h₂ (hkg R hR) hB e z
  refine ⟨fun R hR => (hE R hR).1, C, fun R hR => ?_⟩
  rw [(hE R hR).2, ← tvs_sum (hF R hR), ← eL R]
  have := hC R hR
  rwa [mul_one] at this

end YMFlow.M3.Proofs.Compare
