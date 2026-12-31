module

public import YMFlow.M3.Proofs.FieldEnergyS.LogDetM
public import YMFlow.M3.Proofs.FieldEnergyS.ClauseAll
public import YMFlow.M3.Proofs.FieldEnergyS.PiT
public import YMFlow.Lib.Taylor.Taylor26

/-!
# l.fieldenergy, Part B: the vertices of `-log|det|` along paths on the tori (B:67, B:313)

`QF c` is the kernel `𝒟_c𝒩` on the field labels, `c` the colours of the derivatives at the link of the row. Its coefficients along a
path decay and converge (`QJ_both`). The vertices of the orders one and two are finite sums of its entries (`logdet_eq_one`,
`logdet_eq_two`), hence `VGood` (`logdet_good_one`, `logdet_good_two`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {L : ℕ → ℕ+} {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The selection of the colours `e` for the derivatives. -/
def selC {n : ℕ} (e : Fin n → LieIdx N) (α : LieIdx N) : (Fin n → LieIdx N) × LieIdx N := (e, α)

/-- The kernel `𝒟_e𝒩` at `exp B`. -/
def QF (b : ℕ) (G : GaugeCond N T TT) (L : ℕ → ℕ+) {n : ℕ} (e : Fin n → LieIdx N) (m : ℕ) (i j : FLabT (L m) N)
    (B : Field (Torus (L m)) (Lie N)) : ℝ := ∑' φ : GLabT (L m) N, KD (selC e) i φ B * NF b G L m φ j B

/-- The limit of its coefficients. -/
def QZJ (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) {n : ℕ} (e : Fin n → LieIdx N) : ℕ → FLab N → FLab N → ℝ :=
  YMFlow.Lib.Critical.cv (DZJ (selC e) u) (NZJ b G u)

theorem gDer_sel {R : Type} [CommRing R] [DecidableEq R] {n : ℕ} (is : Fin n → Link R × LieIdx N) (j : Link R × LieIdx N)
    (φ : Pt R × LieIdx N) (B : Field R (Lie N)) (h : ∀ r, (is r).1 = j.1) :
    gDer is j φ B = KD (selC fun r => (is r).2) j φ B := by
  unfold KD selC
  congr 1
  funext r
  exact Prod.ext (h r) rfl

theorem gDer_ne {L : ℕ+} {n : ℕ} (is : Fin n → FLabT L N) (j : FLabT L N) (φ : GLabT L N) (B : Field (Torus L) (Lie N))
    {r : Fin n} (h : (is r).1 ≠ j.1) : gDer is j φ B = 0 := by
  rw [gDer_eq]
  unfold FK
  refine ContinuousMultilinearMap.map_coord_zero _ r ?_
  have h1 : atP j.1 (is r) = none := if_neg h
  beta_reduce
  rw [h1]; rfl

theorem QT_eq {m n : ℕ} (is : Fin n → FLabT (L m) N) (i j : FLabT (L m) N) (B : Field (Torus (L m)) (Lie N)) :
    QT (G.tgT (L m)) (G.onT (L m)) b B is i j = if ∀ r, (is r).1 = i.1 then QF b G L (fun r => (is r).2) m i j B else 0 := by
  unfold QT
  split_ifs with h
  · unfold QF
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun φ _ => by rw [gDer_sel is i φ B h]; rfl
  · push Not at h
    obtain ⟨r, hr⟩ := h
    exact Finset.sum_eq_zero fun φ _ => by rw [gDer_ne is i φ B hr, zero_mul]

/-- Sums over the labels at one link. -/
theorem sum_at_link {L : ℕ+} (e : Link (Torus L)) (f : FLabT L N → ℝ) :
    (∑ j, if e = j.1 then f j else 0) = ∑ β, f (e, β) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e (fun e' _ he => Finset.sum_eq_zero fun β _ => if_neg fun h => he h.symm)
    (by simp)]
  exact Finset.sum_congr rfl fun β _ => if_pos rfl

variable (g : GSeq b G L δ c C)
include g

theorem GSeq.QF_smooth {n : ℕ} (e : Fin n → LieIdx N) (m : ℕ) (i j : FLabT (L m) N) : ContDiffAt ℝ 2 (QF b G L e m i j) 0 :=
  contDiffAt_tsum_fin fun φ => (KD_smooth (selC e) i φ 2).mul (g.NF_smooth m φ j)

variable {a θ M : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)} {u : ℕ → FLab N → ℝ}

/-- **The coefficients of `𝒟_e𝒩` along a path.** -/
theorem GSeq.QJ_both (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (6 * M + 8) * θ ≤ a) (hc : 3 * a ≤ c)
    {n : ℕ} (e : Fin n → LieIdx N) :
    YMFlow.Lib.Critical.Dec (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) a θ (6 * M + 8) (TJ (QF b G L e) γ) ∧
      YMFlow.Lib.Critical.Cvg (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) (TJ (QF b G L e) γ) (QZJ b G u e) := by
  have ha1 : (M + 1) * θ ≤ a := by nlinarith
  have ha2 : (4 * M + 5) * θ ≤ a := by nlinarith
  have ha0 : 0 ≤ a := by nlinarith
  obtain ⟨hN, cN⟩ := g.NJ p hθ hM ha2 hc
  obtain ⟨hD, cD⟩ := g.DJ (selC e) p hθ hM ha1 ha0
  have h2 : 0 ≤ 2 * (M + 1) := by positivity
  have h4 : 0 ≤ 4 * M + 5 := by positivity
  have h3 : (2 * (M + 1) + (4 * M + 5) + 1) * θ ≤ a := by linarith
  have h5 : 2 * (M + 1) + (4 * M + 5) + 1 = 6 * M + 8 := by ring
  have hd := (Dec.cv (h := hD)) hN hθ h2 h4 h3
  rw [h5] at hd
  have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i j, TJ (QF b G L e) γ m n i j =
      YMFlow.Lib.Critical.cv (TJ (fun _ j φ => KD (selC e) j φ) γ m) (TJ (NF b G L) γ m) n i j := by
    filter_upwards [(FPath.comp_smooth (p := p)) g] with m hs n hn i j
    exact YMFlow.Lib.Critical.tc_cv (f := fun i φ s => KD (selC e) i φ (γ m s)) (g := fun φ j s => NF b G L m φ j (γ m s))
      (fun i φ => hs _ (KD_smooth (selC e) i φ 2)) (fun φ j => hs _ (g.NF_smooth m φ j)) hn i j
  exact ⟨hd.congr he, (YMFlow.Lib.Critical.Cvg.cv hD hN cD cN hθ h2 h4 h3).congr he⟩

/-- Small plaquettes along a path. -/
theorem GSeq.small_ev (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) :
    ∀ᶠ m in atTop, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q, absSU (hol (expField (γ m s)) q) ≤ δ := by
  filter_upwards [p.smooth, p.zero] with m h1 h2
  refine eventually_all.2 fun q => ?_
  have h3 : Continuous fun B : Field (Torus (L m)) (Lie N) => absSU (hol (expField B) q) :=
    YMFlow.Lib.Taylor.continuous_absSU_hol q
  have h4 : ContinuousAt (fun s => absSU (hol (expField (γ m s)) q)) 0 := h3.continuousAt.comp h1.continuousAt
  have h5 : absSU (hol (expField (γ m 0)) q) < δ := by
    have : expField (γ m 0) = 1 := by
      rw [h2]; funext e; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
    rw [this]
    have h6 : hol (1 : Field (Torus (L m)) (SU N)) q = 1 := by simp [hol]
    rw [h6, YMFlow.Lib.Critical.absSU_one g.hN]
    exact g.δ0
  exact (h4.eventually (gt_mem_nhds h5)).mono fun s hs => le_of_lt hs

/-- The vertex of order one along a path. -/
theorem GSeq.logdet_B_one (m : ℕ) {B : Field (Torus (L m)) (Lie N)}
    (hs : ∀ q, absSU (hol (expField B) q) ≤ δ) (is : Fin 1 → FLabT (L m) N) :
    dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField B)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) =
      -∑ β, QF b G L ![(is 0).2] m ((is 0).1, β) ((is 0).1, β) B := by
  haveI := g.ok.finite g.hL m
  haveI := Fintype.ofFinite {τ : TT (L m) // (G.tgT (L m)).comp τ}
  rw [logdet_vertex_one (g.onT m) hs is]
  congr 1
  rw [← sum_at_link (is 0).1 fun j => QF b G L ![(is 0).2] m j j B]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QT_eq]
  have e1 : (∀ r, (is r).1 = j.1) ↔ (is 0).1 = j.1 := ⟨fun h => h 0, fun h r => by rw [Subsingleton.elim r 0]; exact h⟩
  have e2 : (fun r => (is r).2) = ![(is 0).2] := by funext r; fin_cases r; rfl
  simp only [e1, e2]

theorem GSeq.logdet_eq_one (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) : ∀ᶠ m in atTop, ∀ is : Fin 1 → FLabT (L m) N,
    (fun s => dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField (γ m s))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) =ᶠ[𝓝 0]
      fun s => -∑ β, QF b G L ![(is 0).2] m ((is 0).1, β) ((is 0).1, β) (γ m s) := by
  filter_upwards [g.small_ev p] with m hm is
  filter_upwards [hm] with s hs using g.logdet_B_one m hs is

/-- The vertex of order two along a path. -/
theorem GSeq.logdet_B_two (m : ℕ) {B : Field (Torus (L m)) (Lie N)}
    (hs : ∀ q, absSU (hol (expField B) q) ≤ δ) (is : Fin 2 → FLabT (L m) N) :
    dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField B)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) =
      -(if (is 0).1 = (is 1).1 then
          ∑ β, QF b G L ![(is 0).2, (is 1).2] m ((is 0).1, β) ((is 0).1, β) B else 0) +
        ∑ β, ∑ β', QF b G L ![(is 0).2] m ((is 0).1, β) ((is 1).1, β') B *
          QF b G L ![(is 1).2] m ((is 1).1, β') ((is 0).1, β) B := by
  haveI := g.ok.finite g.hL m
  haveI := Fintype.ofFinite {τ : TT (L m) // (G.tgT (L m)).comp τ}
  rw [logdet_vertex_two (g.onT m) hs is]
  have e0 : ∀ i : FLabT (L m) N, (fun r => ((![i] : Fin 1 → FLabT (L m) N) r).2) = ![i.2] := fun i => by
    funext r; fin_cases r; rfl
  have e1 : ∀ i j : FLabT (L m) N, (∀ r, ((![i] : Fin 1 → FLabT (L m) N) r).1 = j.1) ↔ i.1 = j.1 := fun i j =>
    ⟨fun h => h 0, fun h r => by rw [Subsingleton.elim r 0]; exact h⟩
  congr 1
  · congr 1
    have h1 : ∀ j, QT (G.tgT (L m)) (G.onT (L m)) b B is j j = if (is 0).1 = j.1 then
        (if (is 0).1 = (is 1).1 then QF b G L ![(is 0).2, (is 1).2] m j j B else 0) else 0 := fun j => by
      rw [QT_eq]
      have e2 : (fun r => (is r).2) = ![(is 0).2, (is 1).2] := by funext r; fin_cases r <;> rfl
      have e3 : (∀ r, (is r).1 = j.1) ↔ (is 0).1 = j.1 ∧ (is 0).1 = (is 1).1 :=
        ⟨fun h => ⟨h 0, (h 0).trans (h 1).symm⟩, fun h r => by
          fin_cases r
          · exact h.1
          · exact h.2.symm.trans h.1⟩
      simp only [e2, e3, ite_and]
    simp only [h1]
    rw [sum_at_link (is 0).1 fun j => if (is 0).1 = (is 1).1 then QF b G L ![(is 0).2, (is 1).2] m j j B else 0]
    split_ifs <;> simp
  · simp only [QT_eq, e0, e1]
    have h2 : ∀ j, (∑ j', (if (is 0).1 = j.1 then QF b G L ![(is 0).2] m j j' B else 0) *
        (if (is 1).1 = j'.1 then QF b G L ![(is 1).2] m j' j B else 0)) =
        if (is 0).1 = j.1 then ∑ β', QF b G L ![(is 0).2] m j ((is 1).1, β') B *
          QF b G L ![(is 1).2] m ((is 1).1, β') j B else 0 := fun j => by
      rw [← sum_at_link (is 1).1 fun j' => QF b G L ![(is 0).2] m j j' B * QF b G L ![(is 1).2] m j' j B]
      split_ifs with h
      · exact Finset.sum_congr rfl fun j' _ => by split_ifs <;> simp
      · simp
    simp only [h2]
    exact sum_at_link (is 0).1 fun j => ∑ β', QF b G L ![(is 0).2] m j ((is 1).1, β') B *
      QF b G L ![(is 1).2] m ((is 1).1, β') j B

theorem GSeq.logdet_eq_two (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) : ∀ᶠ m in atTop, ∀ is : Fin 2 → FLabT (L m) N,
    (fun s => dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField (γ m s))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) =ᶠ[𝓝 0]
      fun s => -(if (is 0).1 = (is 1).1 then
          ∑ β, QF b G L ![(is 0).2, (is 1).2] m ((is 0).1, β) ((is 0).1, β) (γ m s) else 0) +
        ∑ β, ∑ β', QF b G L ![(is 0).2] m ((is 0).1, β) ((is 1).1, β') (γ m s) *
          QF b G L ![(is 1).2] m ((is 1).1, β') ((is 0).1, β) (γ m s) := by
  filter_upwards [g.small_ev p] with m hm is
  filter_upwards [hm] with s hs using g.logdet_B_two m hs is

/-! ## Bounds and limits -/

/-- One bound for all colours. -/
theorem GSeq.QJ_bound (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (6 * M + 8) * θ ≤ a) (hc : 3 * a ≤ c)
    (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ e : Fin n → LieIdx N, ∀ k ≤ 2, ∀ i j,
      |TJ (QF b G L e) γ m k i j| ≤ D * YMFlow.Lib.Critical.wE a θ (6 * M + 8) ((YMFlow.Lib.Critical.fSys N g.hL).nT m i) (YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) m i j) := by
  choose D hD hb using fun e : Fin n → LieIdx N => (g.QJ_both p hθ hM ha hc e).1
  refine ⟨∑ e, D e, Finset.sum_nonneg fun e _ => hD e, ?_⟩
  filter_upwards [eventually_all.2 hb] with m hm e k hk i j
  exact (hm e k hk i j).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun e _ => hD e) (Finset.mem_univ e)) (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le)

/-- The limit of the vertex of order one. -/
def ldZ1 (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) (n : ℕ) (is : Fin 1 → FLab N) : ℝ :=
  -∑ β, QZJ b G u ![(is 0).2] n ((is 0).1, β) ((is 0).1, β)

/-- The limit of the vertex of order two. -/
def ldZ2 (b : ℕ) (G : GaugeCond N T TT) (u : ℕ → FLab N → ℝ) (n : ℕ) (is : Fin 2 → FLab N) : ℝ :=
  -(if (is 0).1 = (is 1).1 then ∑ β, QZJ b G u ![(is 0).2, (is 1).2] n ((is 0).1, β) ((is 0).1, β) else 0) +
    ∑ β, ∑ β', ∑ q ∈ Finset.antidiagonal n, QZJ b G u ![(is 0).2] q.1 ((is 0).1, β) ((is 1).1, β') *
      QZJ b G u ![(is 1).2] q.2 ((is 1).1, β') ((is 0).1, β)

omit g in
theorem tc_neg_fin {B : Type} [Fintype B] {f : B → ℝ → ℝ} {n : ℕ} (hn : n ≤ 2) (hf : ∀ j, ContDiffAt ℝ 2 (f j) 0) :
    taylorCoeff n (fun s => -∑ j, f j s) = -∑ j, taylorCoeff n (f j) := by
  rw [← YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun j _ => (hf j).of_le (by exact_mod_cast hn)]
  unfold taylorCoeff
  rw [iteratedDeriv_fun_neg, neg_div]

omit g in
theorem abs_sum_card_le {B : Type} [Fintype B] {f : B → ℝ} {D : ℝ} (hf : ∀ j, |f j| ≤ D) :
    |∑ j, f j| ≤ Fintype.card B * D :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ D fun j _ => hf j).trans (by simp))

/-- **The vertices of order one.** -/
theorem GSeq.logdet_good_one (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (6 * M + 8) * θ ≤ a)
    (hc : 3 * a ≤ c) {μ κ : ℝ} (hμ : (6 * M + 8) * θ ≤ μ) :
    YMFlow.Lib.Critical.VGood (d := 1) g.hL μ κ (fun m s is =>
      dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField (γ m s))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) (ldZ1 b G u) := by
  have hsm : ∀ᶠ m in atTop, ∀ is : Fin 1 → FLabT (L m) N, ∀ β,
      ContDiffAt ℝ 2 (fun s => QF b G L ![(is 0).2] m ((is 0).1, β) ((is 0).1, β) (γ m s)) 0 := by
    filter_upwards [(FPath.comp_smooth (p := p)) g] with m hs is β using hs _ (g.QF_smooth _ m _ _)
  refine YMFlow.Lib.Critical.VGood.congr (V := fun m s is => -∑ β, QF b G L ![(is 0).2] m ((is 0).1, β) ((is 0).1, β) (γ m s))
    ⟨?_, fun n hn => ?_, fun n hn is => ?_⟩ (g.logdet_eq_one p)
  · filter_upwards [hsm] with m hs is using (ContDiffAt.sum fun β _ => hs is β).neg
  · obtain ⟨D, hD, hb⟩ := g.QJ_bound p hθ hM ha hc 1
    refine ⟨Fintype.card (LieIdx N) * D, by positivity, ?_⟩
    filter_upwards [hsm, hb] with m hs hb is
    rw [tc_neg_fin hn (hs is), abs_neg]
    have h0 : YMFlow.Lib.Critical.vlT is = 0 := by
      unfold YMFlow.Lib.Critical.vlT
      simp only [Fin.sum_univ_one]
      rw [YMFlow.Lib.Poly.pdist_self', Nat.cast_zero]
    have h1 : YMFlow.Lib.Critical.vpT is = (YMFlow.Lib.Critical.fSys N g.hL).nT m (is 0) := by unfold YMFlow.Lib.Critical.vpT; rw [Fin.sum_univ_one]; rfl
    rw [h0, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc]
    refine abs_sum_card_le fun β => (hb _ n hn _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have h2 : YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) m ((is 0).1, β) ((is 0).1, β) = 0 := by
      unfold YMFlow.Lib.Critical.dT; rw [YMFlow.Lib.Poly.pdist_self', Nat.cast_zero]
    unfold YMFlow.Lib.Critical.wE
    rw [h2, h1, Real.exp_le_exp, add_zero, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right hμ ((YMFlow.Lib.Critical.fSys N g.hL).nT_nonneg m (is 0))
  · have h1 : Tendsto (fun m => -∑ β, TJ (QF b G L ![(is 0).2]) γ m n ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β))
        ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β))) atTop (𝓝 (ldZ1 b G u n is)) :=
      (tendsto_finsetSum _ fun β _ => (g.QJ_both p hθ hM ha hc _).2 n hn _ _).neg
    refine h1.congr' ?_
    filter_upwards [hsm] with m hs
    exact (tc_neg_fin hn (hs fun r => (YMFlow.Lib.Critical.fSys N g.hL).pr m (is r))).symm

omit g in
/-- The coefficients of a product of two functions. -/
theorem tc_mul2 {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun s => f s * g s) = ∑ q ∈ Finset.antidiagonal n, taylorCoeff q.1 f * taylorCoeff q.2 g := by
  have h := YMFlow.Lib.Critical.tc_cv (A := Unit) (B := Unit) (C := Unit) (f := fun _ _ => f) (g := fun _ _ => g) (fun _ _ => hf)
    (fun _ _ => hg) hn () ()
  unfold YMFlow.Lib.Critical.cv at h
  simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] using h

omit g in
/-- The arithmetic of the product of two entries. -/
theorem ld_arith {a θ M' μ κ x y d : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hμ : M' * θ ≤ μ) (hκ : κ + M' * θ ≤ a) :
    YMFlow.Lib.Critical.wE a θ M' x d * YMFlow.Lib.Critical.wE a θ M' y d ≤ Real.exp (μ * (x + y)) * Real.exp (-(κ * (2 * d))) := by
  unfold YMFlow.Lib.Critical.wE
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right hμ (add_nonneg hx hy)
  have h2 := mul_le_mul_of_nonneg_right hκ hd
  linarith

/-- **The vertices of order two.** -/
theorem GSeq.logdet_good_two (p : YMFlow.Lib.Critical.FPath g.hL θ M γ u) (hθ : 0 < θ) (hM : 0 ≤ M) (ha : (6 * M + 8) * θ ≤ a)
    (hc : 3 * a ≤ c) {μ κ : ℝ} (hμ : (6 * M + 8) * θ ≤ μ) (hκ : κ + (6 * M + 8) * θ ≤ a) :
    YMFlow.Lib.Critical.VGood (d := 2) g.hL μ κ (fun m s is =>
      dirDeriv (negLogDetT (G.tgT (L m)) (G.onT (L m)) b (expField (γ m s))) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) (ldZ2 b G u) := by
  have hsm : ∀ᶠ m in atTop, ∀ {n : ℕ} (e : Fin n → LieIdx N) (i j : FLabT (L m) N),
      ContDiffAt ℝ 2 (fun s => QF b G L e m i j (γ m s)) 0 := by
    filter_upwards [(FPath.comp_smooth (p := p)) g] with m hs n e i j using hs _ (g.QF_smooth _ m _ _)
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  -- the first part
  have h1 : YMFlow.Lib.Critical.VGood (d := 2) g.hL μ κ (fun m s is => -(if (is 0).1 = (is 1).1 then
      ∑ β, QF b G L ![(is 0).2, (is 1).2] m ((is 0).1, β) ((is 0).1, β) (γ m s) else 0)) fun n is =>
      -(if (is 0).1 = (is 1).1 then ∑ β, QZJ b G u ![(is 0).2, (is 1).2] n ((is 0).1, β) ((is 0).1, β) else 0) := by
    have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ is : Fin 2 → FLabT (L m) N, taylorCoeff n (fun s => -(if (is 0).1 = (is 1).1 then
        ∑ β, QF b G L ![(is 0).2, (is 1).2] m ((is 0).1, β) ((is 0).1, β) (γ m s) else 0)) =
        -(if (is 0).1 = (is 1).1 then
          ∑ β, TJ (QF b G L ![(is 0).2, (is 1).2]) γ m n ((is 0).1, β) ((is 0).1, β) else 0) := by
      filter_upwards [hsm] with m hs n hn is
      by_cases h : (is 0).1 = (is 1).1
      · simp only [if_pos h]; exact tc_neg_fin hn fun β => hs _ _ _
      · simp only [if_neg h, neg_zero]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n
    refine ⟨?_, fun n hn => ?_, fun n hn is => ?_⟩
    · filter_upwards [hsm] with m hs is
      by_cases h : (is 0).1 = (is 1).1
      · simp only [if_pos h]; exact (ContDiffAt.sum fun β _ => hs _ _ _).neg
      · simp only [if_neg h, neg_zero]; exact contDiffAt_const
    · obtain ⟨D, hD, hb⟩ := g.QJ_bound p hθ hM ha hc 2
      refine ⟨Fintype.card (LieIdx N) * D, by positivity, ?_⟩
      filter_upwards [he, hb] with m he hb is
      rw [he n hn is, abs_neg]
      split_ifs with h
      swap
      · rw [abs_zero]; positivity
      have h0 : YMFlow.Lib.Critical.vlT is = 0 := by
        unfold YMFlow.Lib.Critical.vlT
        simp only [Fin.sum_univ_two, h, YMFlow.Lib.Poly.pdist_self', Nat.cast_zero, add_zero]
      rw [h0, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc]
      refine abs_sum_card_le fun β => (hb _ n hn _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
      have h2 : YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) m ((is 0).1, β) ((is 0).1, β) = 0 := by
        unfold YMFlow.Lib.Critical.dT; rw [YMFlow.Lib.Poly.pdist_self', Nat.cast_zero]
      have h3 : (YMFlow.Lib.Critical.fSys N g.hL).nT m ((is 0).1, β) ≤ YMFlow.Lib.Critical.vpT is :=
        Finset.single_le_sum (f := fun r => (pdist (is r).1.1 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 0)
      unfold YMFlow.Lib.Critical.wE
      rw [h2, Real.exp_le_exp, add_zero, mul_zero, sub_zero]
      exact mul_le_mul hμ h3 ((YMFlow.Lib.Critical.fSys N g.hL).nT_nonneg m _) hμ0
    · have h2 : Tendsto (fun m => -(if (is 0).1 = (is 1).1 then ∑ β, TJ (QF b G L ![(is 0).2, (is 1).2]) γ m n
          ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β)) ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β)) else 0)) atTop
          (𝓝 (-(if (is 0).1 = (is 1).1 then ∑ β, QZJ b G u ![(is 0).2, (is 1).2] n ((is 0).1, β) ((is 0).1, β) else 0))) := by
        refine Tendsto.neg ?_
        split_ifs
        · exact tendsto_finsetSum _ fun β _ => (g.QJ_both p hθ hM ha hc _).2 n hn _ _
        · exact tendsto_const_nhds
      refine h2.congr' ?_
      filter_upwards [he, YMFlow.Lib.Critical.projLink_eq_ev g.hL (is 0).1 (is 1).1] with m he hl
      refine Eq.trans ?_ (he n hn fun r => (YMFlow.Lib.Critical.fSys N g.hL).pr m (is r)).symm
      have h3 : ((YMFlow.Lib.Critical.fSys N g.hL).pr m (is 0)).1 = ((YMFlow.Lib.Critical.fSys N g.hL).pr m (is 1)).1 ↔ (is 0).1 = (is 1).1 := hl
      simp only [h3]
      rfl
  -- the second part
  have h2 : YMFlow.Lib.Critical.VGood (d := 2) g.hL μ κ (fun m s is => ∑ β, ∑ β', QF b G L ![(is 0).2] m ((is 0).1, β) ((is 1).1, β') (γ m s) *
      QF b G L ![(is 1).2] m ((is 1).1, β') ((is 0).1, β) (γ m s)) fun n is =>
      ∑ β, ∑ β', ∑ q ∈ Finset.antidiagonal n, QZJ b G u ![(is 0).2] q.1 ((is 0).1, β) ((is 1).1, β') *
        QZJ b G u ![(is 1).2] q.2 ((is 1).1, β') ((is 0).1, β) := by
    have he : ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ is : Fin 2 → FLabT (L m) N, taylorCoeff n (fun s => ∑ β, ∑ β',
        QF b G L ![(is 0).2] m ((is 0).1, β) ((is 1).1, β') (γ m s) *
          QF b G L ![(is 1).2] m ((is 1).1, β') ((is 0).1, β) (γ m s)) = ∑ β, ∑ β', ∑ q ∈ Finset.antidiagonal n,
        TJ (QF b G L ![(is 0).2]) γ m q.1 ((is 0).1, β) ((is 1).1, β') *
          TJ (QF b G L ![(is 1).2]) γ m q.2 ((is 1).1, β') ((is 0).1, β) := by
      filter_upwards [hsm] with m hs n hn is
      have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
      rw [YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun β _ =>
        (ContDiffAt.sum fun β' _ => (hs _ _ _).mul (hs _ _ _)).of_le hn']
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun β' _ => ((hs _ _ _).mul (hs _ _ _)).of_le hn']
      exact Finset.sum_congr rfl fun β' _ => tc_mul2 (hs _ _ _) (hs _ _ _) hn
    refine ⟨?_, fun n hn => ?_, fun n hn is => ?_⟩
    · filter_upwards [hsm] with m hs is
      exact ContDiffAt.sum fun β _ => ContDiffAt.sum fun β' _ => (hs _ _ _).mul (hs _ _ _)
    · obtain ⟨D, hD, hb⟩ := g.QJ_bound p hθ hM ha hc 1
      set k : ℝ := ((Fintype.card (LieIdx N) : ℕ) : ℝ)
      refine ⟨k * (k * (3 * (D * D))), by positivity, ?_⟩
      filter_upwards [he, hb] with m he hb is
      rw [he n hn is]
      set x := (YMFlow.Lib.Critical.fSys N g.hL).nT m (is 0)
      set y := (YMFlow.Lib.Critical.fSys N g.hL).nT m (is 1)
      set d := (pdist (is 0).1.1 (is 1).1.1 : ℝ)
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have e1 : YMFlow.Lib.Critical.vpT is = x + y := by unfold YMFlow.Lib.Critical.vpT; rw [Fin.sum_univ_two]; rfl
      have e2 : YMFlow.Lib.Critical.vlT is = 2 * d := by
        unfold YMFlow.Lib.Critical.vlT
        simp only [Fin.sum_univ_two, YMFlow.Lib.Poly.pdist_self', Nat.cast_zero, zero_add, add_zero]
        rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps (is 1).1.1 (is 0).1.1]; ring
      have hw := ld_arith (a := a) (M' := 6 * M + 8) hd0 ((YMFlow.Lib.Critical.fSys N g.hL).nT_nonneg m (is 0))
        ((YMFlow.Lib.Critical.fSys N g.hL).nT_nonneg m (is 1)) hμ hκ
      have hQ : ∀ β β', |∑ q ∈ Finset.antidiagonal n, TJ (QF b G L ![(is 0).2]) γ m q.1 ((is 0).1, β) ((is 1).1, β') *
          TJ (QF b G L ![(is 1).2]) γ m q.2 ((is 1).1, β') ((is 0).1, β)| ≤
          3 * (D * D) * (Real.exp (μ * (x + y)) * Real.exp (-(κ * (2 * d)))) := fun β β' => by
        have e3 : YMFlow.Lib.Critical.dT (YMFlow.Lib.Critical.fSys N g.hL) (YMFlow.Lib.Critical.fSys N g.hL) m ((is 1).1, β') ((is 0).1, β) = d := by
          rw [YMFlow.Lib.Critical.dT_comm]; rfl
        refine YMFlow.Lib.Critical.cv_term_le (A := FLabT (L m) N) (B := FLabT (L m) N) (C := FLabT (L m) N)
          (t := TJ (QF b G L ![(is 0).2]) γ m) (t' := TJ (QF b G L ![(is 1).2]) γ m) hn hD hD (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le
          (w := YMFlow.Lib.Critical.wE a θ (6 * M + 8) x d) (w' := YMFlow.Lib.Critical.wE a θ (6 * M + 8) y d) (fun n hn => hb _ n hn _ _) (fun n hn => ?_) hw
        have h3 := hb ![(is 1).2] n hn ((is 1).1, β') ((is 0).1, β)
        rw [e3] at h3
        exact h3
      rw [e1, e2, mul_assoc, mul_assoc k, mul_assoc k]
      exact abs_sum_card_le fun β => abs_sum_card_le fun β' => hQ β β'
    · have h3 : Tendsto (fun m => ∑ β, ∑ β', ∑ q ∈ Finset.antidiagonal n,
          TJ (QF b G L ![(is 0).2]) γ m q.1 ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β)) ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 1).1, β')) *
            TJ (QF b G L ![(is 1).2]) γ m q.2 ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 1).1, β')) ((YMFlow.Lib.Critical.fSys N g.hL).pr m ((is 0).1, β)))
          atTop (𝓝 (∑ β, ∑ β', ∑ q ∈ Finset.antidiagonal n, QZJ b G u ![(is 0).2] q.1 ((is 0).1, β) ((is 1).1, β') *
            QZJ b G u ![(is 1).2] q.2 ((is 1).1, β') ((is 0).1, β))) :=
        tendsto_finsetSum _ fun β _ => tendsto_finsetSum _ fun β' _ => tendsto_finsetSum _ fun q hq => by
          have hq' := Finset.mem_antidiagonal.1 hq
          exact ((g.QJ_both p hθ hM ha hc _).2 q.1 (by omega) _ _).mul ((g.QJ_both p hθ hM ha hc _).2 q.2 (by omega) _ _)
      refine h3.congr' ?_
      filter_upwards [he] with m he
      exact (he n hn fun r => (YMFlow.Lib.Critical.fSys N g.hL).pr m (is r)).symm
  exact (h1.add h2).congr (g.logdet_eq_two p)

end YMFlow.M3.Proofs.FieldEnergyS
