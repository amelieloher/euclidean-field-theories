module

public import YMFlow.M3.Proofs.FieldEnergyS.GVal

/-!
# l.fieldenergy, Part B: the density of the graph sum converges along coarse lines (B:67-69)

`GR`: the choice of the rates. `CSeq.eB_tendsto`: along coarse fields which grow at most like `e^{θ|f|}` and converge, the
coefficient of `s²` of the density at the cell of the origin converges to `eLim`, the sum of the values of the graphs with the
limits of the vertices and of the lines.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ}

/-! ## The rates -/

/-- One constant of `conn_bound` for all graphs. -/
theorem graphs_const : ∃ k : ℝ, 1 ≤ k ∧ ∀ n q : ℕ, n < 3 → q < 7 → ∀ Γ : VacGraph n q, GOK Γ → ∀ s₀ : Fin q,
    ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D := by
  have h : ∀ i : (Σ nq : Fin 3 × Fin 7, VacGraph nq.1 nq.2 × Fin nq.2), ∃ k : ℝ, 0 ≤ k ∧ (GOK i.2.1 →
      ∀ D : Fin i.1.2 → Fin i.1.2 → ℝ, PMet D → ∑ s, D s i.2.2 ≤ k * slen i.2.1 D) := by
    rintro ⟨nq, Γ, s₀⟩
    by_cases hΓ : GOK Γ
    · obtain ⟨k, hk, h⟩ := conn_bound hΓ.1 hΓ.2.1 s₀
      exact ⟨k, hk.le, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hΓ⟩
  choose k hk h using h
  refine ⟨1 + ∑ i, k i, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hk i; linarith, ?_⟩
  intro n q hn hq Γ hΓ s₀ D hD
  have h1 := h ⟨(⟨n, hn⟩, ⟨q, hq⟩), Γ, s₀⟩ hΓ D hD
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hD.slen_nonneg Γ))
  have := Finset.single_le_sum (f := k) (fun i _ => hk i) (Finset.mem_univ ⟨(⟨n, hn⟩, ⟨q, hq⟩), Γ, s₀⟩)
  linarith

/-- The rates of the decay of the vertices and lines and of the growth of the coarse fields. -/
structure GR (K : Construction N ε) (c₀ c : ℝ) (c₁ : ℕ → ℝ) (k a θ μ κ : ℝ) : Prop where
  hr : YMFlow.Lib.Critical.Rates K c c₁ a θ
  hμ : 102 * θ ≤ μ
  hk : 4 * μ * k ≤ κ
  hκ : κ + μ ≤ a
  hc : 400 * κ ≤ c₀
  k1 : 1 ≤ k

theorem GR.exists (K : Construction N ε) {c₀ c : ℝ} {c₁ : ℕ → ℝ} {k : ℝ} (h0 : 0 < c₀) (hc : 0 < c) (h1 : ∀ n, 0 < c₁ n)
    (hk : 1 ≤ k) : ∃ a θ μ κ, GR K c₀ c c₁ k a θ μ κ := by
  have hb : (0 : ℝ) < K.b := by exact_mod_cast lt_of_lt_of_le (by norm_num) K.three_le_b
  set m₁ : ℝ := min (c₁ 0) (min (c₁ 1) (c₁ 2))
  have hm : 0 < m₁ := lt_min (h1 0) (lt_min (h1 1) (h1 2))
  have hmn : ∀ n ≤ 2, m₁ ≤ c₁ n := fun n hn => by
    interval_cases n
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set a : ℝ := min (c / 3) (m₁ / (K.b + 2))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  set κ : ℝ := min (a / 2) (c₀ / 400)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  set μ : ℝ := κ / (4 * k)
  have hk0 : 0 < k := by linarith
  have hμ : 0 < μ := by positivity
  have hμκ : 4 * μ * k = κ := by simp only [μ]; field_simp
  have hμκ' : 4 * μ ≤ κ := by rw [← hμκ]; exact le_mul_of_one_le_right (by positivity) hk
  have hκa : κ ≤ a / 2 := min_le_left _ _
  refine ⟨a, μ / 1000, μ, κ, ⟨by positivity, by linarith, ?_, fun n hn => ?_⟩, by linarith, hμκ.le, by linarith, ?_, hk⟩
  · have : a ≤ c / 3 := min_le_left _ _
    linarith
  · have h3 : a ≤ m₁ / (K.b + 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have := hmn n hn
    linarith
  · have : κ ≤ c₀ / 400 := min_le_right _ _
    linarith

/-! ## The limits -/

variable {T : Type} {TT : ℕ+ → Type}

/-- The limit of the vertices of `-log|det|`. -/
def ldZ (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) : (d : ℕ) → ℕ → (Fin d → FLab N) → ℝ
  | 1 => ldZ1 b G u
  | 2 => ldZ2 b G u
  | _ => fun _ _ => 0

/-- The limits of the vertices for the limits `v` of the coarse and `u` of the critical fields. -/
def vL (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT)
    (v u : ℕ → FLab N → ℝ) : VKind → (d : ℕ) → ℕ → (Fin d → FLab N) → ℝ
  | .phi, _ => YMFlow.Lib.Critical.phiZ K W0 v u
  | .w1, _ => fun n is => ∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W1.toLocalTerms (fun _ => True) u n is q.1 q.2
  | .w2, _ => fun n is => ∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W2.toLocalTerms (fun _ => True) u n is q.1 q.2
  | .logh, _ => YMFlow.Lib.Critical.haarZ H
  | .logdet, d => ldZ K.b G u d

/-- The limit of a contraction. -/
def gLim (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT)
    (v u : ℕ → FLab N → ℝ) (LZ : ℕ → FLab N → FLab N → ℝ) {n q : ℕ} (Γ : VacGraph n q) : ℝ :=
  if h : 0 < q then ∑' ℓ : Fin q → FLab N, if InCellB K.b (ℓ ⟨0, h⟩).1.1 then
    coefProdN (fZ Γ (fun w => vL K W0 W1 W2 H G v u (Γ.kind w) (Γ.deg w)) LZ ℓ) 2 else 0
  else ∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W2.toLocalTerms (InCellB K.b) u 2 (Fin.elim0 : Fin 0 → FLab N) q.1 q.2

/-- **The limit of the density.** -/
def eLim (K : Construction N ε) (W0 W1 W2 : LocalAction N c₀ Cj) (H : HaarChart N) (G : GaugeCond N T TT)
    (v u : ℕ → FLab N → ℝ) (LZ : ℕ → FLab N → FLab N → ℝ) : ℝ :=
  ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ∑ Γ : VacGraph nm.1 nm.2,
    if GOK Γ then gCo Γ * gLim K W0 W1 W2 H G v u LZ Γ else 0

/-! ## The cell at the origin -/

/-- The cell at a coarse point. -/
def cellAt (K : Construction N ε) (Lc : ℕ → ℕ+) (m : ℕ) (y : Pt (Torus (Lc m))) (x : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m))) : Prop :=
  M2.cellT K.b (Lc m) x = y

theorem cellZ_zero_iff {b : ℕ} (hb : 0 < b) (x : Pt ℤ) : M2.cellZ b x = 0 ↔ InCellB b x := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  constructor
  · intro h i
    have h1 : x i / (b : ℤ) = 0 := congrFun h i
    have h2 := Int.emod_add_mul_ediv (x i) b
    rw [h1, mul_zero, add_zero] at h2
    rw [← h2]
    exact ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩
  · intro h
    funext i
    exact Int.ediv_eq_zero_of_lt (h i).1 (h i).2

theorem cellAt_ev (K : Construction N ε) {Lc : ℕ → ℕ+} (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (x : Pt ℤ) :
    ∀ᶠ m in atTop, (cellAt K Lc m 0 (proj (YMFlow.Lib.Critical.fS K Lc m) x) ↔ InCellB K.b x) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  filter_upwards [YMFlow.Lib.Critical.proj_eq_ev hL (M2.cellZ K.b x) 0] with m hm
  unfold cellAt
  have h0 : proj (Lc m) (0 : Pt ℤ) = 0 := by funext k; simp [proj]
  rw [YMFlow.Lib.Critical.cellT_pr (YMFlow.Lib.Critical.fS_cp m), ← cellZ_zero_iff hb, ← hm, h0]

theorem cellAt_bd (K : Construction N ε) (Lc : ℕ → ℕ+) (m : ℕ) (x : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m))) (hx : cellAt K Lc m 0 x) :
    (pdist x 0 : ℝ) ≤ K.b := by
  have h := YMFlow.Lib.Critical.pdist_le_cellT (YMFlow.Lib.Critical.fS_cp (K := K) (Lc := Lc) m) x 0
  unfold cellAt at hx
  rw [hx, YMFlow.Lib.Critical.cellT_zero, YMFlow.Lib.Poly.pdist_self', mul_zero, zero_add] at h
  exact_mod_cast h

theorem cellAt_part (K : Construction N ε) (Lc : ℕ → ℕ+) (m : ℕ) (x : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m))) :
    ∃! y, cellAt K Lc m y x := ⟨_, rfl, fun _ h => h.symm⟩

/-! ## The convergence -/

variable {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ}
  {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ} {k a θ μ κ : ℝ}

theorem GR.pos (R : GR K c₀ c c₁ k a θ μ κ) : 0 < μ ∧ 4 * μ ≤ κ ∧ 1000 * θ ≤ c₀ := by
  have h1 := R.hr.θ0
  have h2 := R.hμ
  have h3 : 0 < μ := by linarith
  have h4 : 4 * μ ≤ κ := (le_mul_of_one_le_right (by positivity) R.k1).trans R.hk
  have := R.hc
  exact ⟨h3, h4, by linarith⟩

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj)
  (H : HaarChart N) (R : GR K c₀ c c₁ k a θ μ κ) {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}
  (hA : YMFlow.Lib.Critical.CLine h.hL θ A u)
include g R hA

/-- **The vertices along a coarse line.** -/
theorem CSeq.vB_good {κ' : VKind} {d : ℕ} (hd : 0 < d) (hd6 : d ≤ 6) (hld : κ' = .logdet → d ≤ 2) :
    YMFlow.Lib.Critical.VGood (d := d) h.hLf μ κ (fun m s is => vB K W0 W1 W2 H G UT m κ' is (s • A m))
      (vL K W0 W1 W2 H G (YMFlow.Lib.Critical.lnJ u) (YMFlow.Lib.Critical.ulim UZ u) κ' d) := by
  obtain ⟨hμ0, hμκ, hθc⟩ := R.pos
  have hθ := R.hr.θ0
  have hμ := R.hμ
  have hκ0 : 0 < κ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd6' : (d : ℝ) ≤ 6 := by exact_mod_cast hd6
  have p := h.fpath H hA hθ (R.hr.le (by norm_num)) R.hr.ac₁'
  have e1 : 4 * (d : ℝ) * κ / (4 * d) = κ := by field_simp
  have hκ1 : 4 * μ < 4 * (d : ℝ) * κ := by
    have : κ ≤ d * κ := le_mul_of_one_le_left hκ0.le hd1
    linarith
  have hκ2 : μ + 4 * (d : ℝ) * κ * d ≤ c₀ / 2 := by
    have h1 : (d : ℝ) * d ≤ 36 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hκ0.le
    have := R.hc
    nlinarith
  have hact : ∀ W : LocalAction N c₀ Cj, YMFlow.Lib.Critical.VGood (d := d) h.hLf μ κ (fun m s is =>
      dirDeriv (fun A' => W.onTorus (expMul A' (UT m (expField (s • A m))))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is))
      fun n is => ∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W.toLocalTerms (fun _ => True) (YMFlow.Lib.Critical.ulim UZ u) n is q.1 q.2 := fun W => by
    have h1 := YMFlow.Lib.Critical.act_good W.toLocalTerms hd p hθ.le (by norm_num) (μ := μ) (by linarith) hκ1 hκ2
    rw [e1] at h1
    refine h1.congr (Eventually.of_forall fun m is => ?_)
    filter_upwards [h.gam_exp A m] with s hs
    rw [hs]
  cases κ' with
  | phi =>
    have h1 := h.phi_vertex H hA hθ (R.hr.le (by norm_num)) R.hr.ac₁' hd (μ := μ) (by linarith) hκ1 hκ2
    rw [e1] at h1
    refine h1.congr (Eventually.of_forall fun m is => ?_)
    filter_upwards [h.gam_exp A m] with s hs
    unfold YMFlow.Lib.Critical.vPhi
    rw [hs]; rfl
  | w1 => exact hact W1
  | w2 => exact hact W2
  | logh => exact YMFlow.Lib.Critical.logh_good H hd hμ0.le
  | logdet =>
    have h32 : (6 * 4 + 8) * θ ≤ a := (R.hr.le (by norm_num))
    have e2 : ∀ m (is : Fin d → FLabT (YMFlow.Lib.Critical.fS K Lc m) N), (fun s => vB K W0 W1 W2 H G UT m .logdet is (s • A m)) =ᶠ[𝓝 0]
        fun s => dirDeriv (negLogDetT (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) K.b (expField (YMFlow.Lib.Critical.gam K UT A m s))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) :=
      fun m is => by
        filter_upwards [h.gam_exp A m] with s hs
        rw [hs]; rfl
    have hd2 := hld rfl
    obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
    · exact (g.logdet_good_one p hθ (by norm_num) h32 R.hr.ac (μ := μ) (κ := κ) (by linarith)).congr (Eventually.of_forall e2)
    · exact (g.logdet_good_two p hθ (by norm_num) h32 R.hr.ac (μ := μ) (κ := κ) (by linarith)
        (by have := R.hκ; linarith)).congr (Eventually.of_forall e2)

/-- **The contractions along a coarse line.** -/
theorem CSeq.gB0_tendsto (hk : ∀ n q : ℕ, n < 3 → q < 7 → ∀ Γ : VacGraph n q, GOK Γ → ∀ s₀ : Fin q,
    ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D) {n q : ℕ} (hn : n < 3) (hq : q < 7) {Γ : VacGraph n q}
    (hΓ : GOK Γ) : Tendsto (fun m => taylorCoeff 2 fun s : ℝ => gB0 K W0 W1 W2 H G UT m (cellAt K Lc m 0) Γ (s • A m)) atTop
      (𝓝 (gLim K W0 W1 W2 H G (YMFlow.Lib.Critical.lnJ u) (YMFlow.Lib.Critical.ulim UZ u) (lZJ K G UZ CZ u) Γ)) := by
  obtain ⟨hμ0, hμκ, hθc⟩ := R.pos
  have hθ := R.hr.θ0
  have hμ := R.hμ
  have hκ := R.hκ
  unfold gB0 gValT gLim
  by_cases h0 : 0 < q
  · simp only [dif_pos h0]
    have hv := order_vertices hΓ.1 hΓ.2.1 hΓ.2.2 h0
    have hL := (CSeq.LJ_both (h := h)) g H hA R.hr
    have hd6 : ∀ v, Γ.deg v ≤ 6 := fun v => by
      have h1 : Γ.deg v ≤ Fintype.card (Fin q) := Finset.card_le_univ _
      rw [Fintype.card_fin] at h1
      omega
    have hn' : ((n : ℝ)) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have h1 := (contr_tendsto (Γ := Γ) (V := fun v m s is => vB K W0 W1 W2 H G UT m (Γ.kind v) is (s • A m))
      (LT := fun m s i j => lF K W0 UT G m i j (s • A m)) hμ0.le
      (fun v => (CSeq.vB_good (h := h)) g W1 W2 H R hA (hv v).1 (hd6 v) (hv v).2.2)
      (Eventually.of_forall fun m i j => ContDiffAt.comp (g := lF K W0 UT G m i j) (0 : ℝ)
        (by simpa using (CSeq.lF_smooth (h := h)) g H m i j) (YMFlow.Lib.Critical.line_smooth _)) hL.1 hL.2 (by linarith) (by linarith) hμ0 ⟨0, h0⟩
      (hk n q hn hq Γ hΓ ⟨0, h0⟩) ?_ (cellAt_ev K h.hL) (Eventually.of_forall fun m x hx => cellAt_bd K Lc m x hx)
      (le_refl 2)).2
    · refine h1.congr fun m => ?_
      congr 1
      funext s
      unfold ctrT
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Fintype.prod_sum_type]
      rfl
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith [R.k1])) R.hk
      nlinarith
  · simp only [dif_neg h0]
    have p := h.fpath H hA hθ (R.hr.le (by norm_num)) R.hr.ac₁'
    refine (onX_cell W2.toLocalTerms (cellAt_ev K h.hL) (Eventually.of_forall fun m x hx => cellAt_bd K Lc m x hx) p hθ.le
      (by norm_num) (by linarith) (le_refl 2)).2.congr fun m => ?_
    refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ 2
    filter_upwards [h.gam_exp A m] with s hs
    rw [hs]

/-- **The density along a coarse line.** -/
theorem CSeq.eB_tendsto (hk : ∀ n q : ℕ, n < 3 → q < 7 → ∀ Γ : VacGraph n q, GOK Γ → ∀ s₀ : Fin q,
    ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D) :
    Tendsto (fun m => taylorCoeff 2 fun s : ℝ => eB K W0 W1 W2 H G UT m (cellAt K Lc m 0) (s • A m)) atTop
      (𝓝 (eLim K W0 W1 W2 H G (YMFlow.Lib.Critical.lnJ u) (YMFlow.Lib.Critical.ulim UZ u) (lZJ K G UZ CZ u))) := by
  have hs : ∀ m (nm : ℕ × ℕ) (Γ : VacGraph nm.1 nm.2), ContDiffAt ℝ 2 (fun s : ℝ =>
      if GOK Γ then gCo Γ * gB0 K W0 W1 W2 H G UT m (cellAt K Lc m 0) Γ (s • A m) else 0) 0 := fun m nm Γ => by
    split_ifs with hΓ
    · exact contDiffAt_const.mul (ContDiffAt.comp (g := gB0 K W0 W1 W2 H G UT m (cellAt K Lc m 0) Γ) (0 : ℝ)
        (by simpa using (CSeq.gB0_smooth (h := h)) g W1 W2 H m _ hΓ) (YMFlow.Lib.Critical.line_smooth _))
    · exact contDiffAt_const
  have e : ∀ m, taylorCoeff 2 (fun s : ℝ => eB K W0 W1 W2 H G UT m (cellAt K Lc m 0) (s • A m)) =
      ∑ nm ∈ Finset.range 3 ×ˢ Finset.range 7, ∑ Γ : VacGraph nm.1 nm.2, taylorCoeff 2 fun s : ℝ =>
        if GOK Γ then gCo Γ * gB0 K W0 W1 W2 H G UT m (cellAt K Lc m 0) Γ (s • A m) else 0 := fun m => by
    have h1 := YMFlow.Lib.Taylor.taylorCoeff_sum_Output (Finset.range 3 ×ˢ Finset.range 7)
      (fun (nm : ℕ × ℕ) (s : ℝ) => ∑ Γ : VacGraph nm.1 nm.2,
        if GOK Γ then gCo Γ * gB0 K W0 W1 W2 H G UT m (cellAt K Lc m 0) Γ (s • A m) else 0) 2
      fun nm _ => ContDiffAt.sum fun Γ _ => hs m nm Γ
    exact h1.trans (Finset.sum_congr rfl fun nm _ =>
      YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun Γ _ => hs m nm Γ)
  simp only [e]
  unfold eLim
  refine tendsto_finsetSum _ fun nm hnm => tendsto_finsetSum _ fun Γ _ => ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnm
  by_cases hΓ : GOK Γ
  · simp only [if_pos hΓ, YMFlow.Lib.Taylor.taylorCoeff_const_mul]
    exact ((CSeq.gB0_tendsto (h := h)) g W1 W2 H R hA hk hnm.1 hnm.2 hΓ).const_mul _
  · simp only [if_neg hΓ, YMFlow.Lib.Taylor.taylorCoeff_zero_fun]
    exact tendsto_const_nhds

end YMFlow.M3.Proofs.FieldEnergyS
