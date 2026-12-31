module

public import SigmaModel.Proofs.Obs.Initial.GeneralWeights
public import SigmaModel.Proofs.Bg.Polymer.Count.Animals

/-!
# Component tour bounds for InitialDensity (L1096–L1103)
Adapted from an earlier version in this project.
-/

@[expose] public section

open scoped Classical
namespace SigmaModel.InitialGeneral

variable {n : ℕ} {G : Type} [AddCommGroup G] {T : Periods G}

/-- the degree bound -/
def deg (M : ℕ) : ℕ := 2 * (4 * M + 5) ^ 2

theorem geom_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) (m : ℕ) : ∑ i ∈ Finset.range m, s ^ (i + 1) ≤
  2 * s := by
  have h2 := mul_neg_geom_sum s m
  have h3 : 0 ≤ ∑ i ∈ Finset.range m, s ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  have h4 : ∑ i ∈ Finset.range m, s ^ i ≤ 2 := by nlinarith [pow_nonneg h0 m]
  calc ∑ i ∈ Finset.range m, s ^ (i + 1) = s * ∑ i ∈ Finset.range m, s ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 2 * s := by nlinarith

/-! ### Loads and the weighted sum -/

/-- the graph of touching bonds -/
def touchG (T : Periods G) (M : ℕ) : SimpleGraph (EdgeOf G) where
  Adj a b := a ≠ b ∧ ¬ Disjoint (near T M a) (near T M b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem linked_connected {M : ℕ} {J : Finset (EdgeOf G)} (hne : J.Nonempty) (h : Linked T M J) :
    ((touchG T M).induce (J : Set (EdgeOf G))).Connected := by
  have : Nonempty (J : Set (EdgeOf G)) := hne.to_subtype
  refine ⟨fun e f => ?_⟩
  have key : ∀ g, Relation.ReflTransGen (Touch T M J) e.1 g → ∀ hg : g ∈ J,
      ((touchG T M).induce (J : Set (EdgeOf G))).Reachable e ⟨g, hg⟩ := by
    intro g hg
    induction hg with
    | refl => exact fun _ => .refl _
    | @tail b c _ hbc ih =>
      intro hc
      by_cases heq : b = c
      · subst heq; exact ih hc
      · refine (ih hbc.1).trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨heq, hbc.2.2⟩
  exact key f.1 (h e.1 e.2 f.1 f.2) f.2

theorem mem_box_of_touch {M : ℕ} {a b : EdgeOf G} (h : ¬ Disjoint (near T M a) (near T M b)) : b.1 ∈
  box T (2 * M + 2) a.1 := by
  obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.mp h
  have := box_trans (near_sub_box M a h1) (box_symm (near_sub_box M b h2))
  rwa [show M + 1 + (M + 1) = 2 * M + 2 by ring] at this

/-- the integer `a` cut off at distance `i` from zero -/
def cut (a : ℤ) (i : ℕ) : ℤ := max (-(i : ℤ)) (min a i)

theorem siteDist_vec_vec (x : G) (a b a' b' : ℤ) :
    T.graphDist (x + vec T a b) (x + vec T a' b') ≤ (a - a').natAbs + (b - b').natAbs := by
  have e : x + vec T a b = x + vec T a' b' + vec T (a - a') (b - b') := by
    rw [add_assoc, vec_add]; simp
  rw [e]; exact siteDist_vec (T := T) _ _ _

/-- two sites in a box T are joined by a lattice walk with a given number of steps -/
theorem walk_between {K : ℕ} {x y : G} (h : y ∈ box T K x) :
    ∃ c : ℕ → G, c 0 = x ∧ c (2 * K) = y ∧ ∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1 := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  rw [abs_le] at h1 h2
  refine ⟨fun i => x + vec T (cut a i) (cut b (i - K)), ?_, ?_, fun i => (siteDist_vec_vec (T := T)
    _ _ _ _ _).trans ?_⟩
  · have e1 : cut a 0 = 0 := by unfold cut; omega
    have e2 : cut b (0 - K : ℕ) = 0 := by unfold cut; omega
    change x + vec T (cut a 0) (cut b (0 - K)) = x
    rw [e1, e2, vec_zero, add_zero]
  · have e1 : cut a (2 * K) = a := by unfold cut; omega
    have e2 : cut b (2 * K - K) = b := by unfold cut; omega
    simp only [e1, e2]
  · unfold cut; omega

/-- a lattice walk through given points -/
theorem walk_through {K : ℕ} (hK : 0 < K) (W : ℕ → G) (h : ∀ k, W (k + 1) ∈ box T K (W k)) :
    ∃ c : ℕ → G, (∀ i, T.graphDist (c i) (c (i + 1)) ≤ 1) ∧ ∀ k, c (2 * K * k) = W k := by
  choose c h0 h1 h2 using fun k => walk_between (h k)
  have hD : 0 < 2 * K := by omega
  refine ⟨fun i => c (i / (2 * K)) (i % (2 * K)), fun i => ?_, fun k => ?_⟩
  · rcases Nat.lt_or_ge (i % (2 * K) + 1) (2 * K) with hlt | hge
    · have e1 : (i + 1) / (2 * K) = i / (2 * K) := by
        have := Nat.div_add_mod i (2 * K)
        exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [Nat.succ_mul, mul_comm]; omega)
      have e2 : (i + 1) % (2 * K) = i % (2 * K) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * K), Nat.mod_eq_of_lt hlt]
      simp only [e1, e2]; exact h2 _ _
    · have hlt := Nat.mod_lt i hD
      have e0 : i % (2 * K) + 1 = 2 * K := by omega
      have hd : i + 1 = 2 * K * (i / (2 * K) + 1) := by
        have := Nat.div_add_mod i (2 * K)
        rw [Nat.mul_add, mul_one]; omega
      have e1 : (i + 1) / (2 * K) = i / (2 * K) + 1 := by rw [hd, Nat.mul_div_cancel_left _ hD]
      have e2 : (i + 1) % (2 * K) = 0 := by rw [hd, Nat.mul_mod_right]
      simp only [e1, e2, h0]
      have := h2 (i / (2 * K)) (i % (2 * K))
      rwa [e0, h1] at this
  · simp only [Nat.mul_div_cancel_left _ hD, Nat.mul_mod_right, h0]

/-- the nine points about a site, at offsets `0, ± M` on each axis -/
def spot (T : Periods G) (M : ℕ) (x : G) (k : ℕ) : G :=
  x + vec T (M * ((k % 3 : ℕ) - 1 : ℤ)) (M * ((k / 3 % 3 : ℕ) - 1 : ℤ))

theorem spot_mem (M : ℕ) (x : G) (k : ℕ) : spot T M x k ∈ box T M x := by
  have key : ∀ d : ℕ, d < 3 → |(M : ℤ) * ((d : ℤ) - 1)| ≤ M := by
    intro d hd
    interval_cases d <;> simp
  exact mem_box.mpr ⟨_, _, key _ (Nat.mod_lt _ (by norm_num)), key _ (Nat.mod_lt _ (by norm_num)),
    rfl⟩

theorem near_axis {M : ℕ} (hM : 2 ≤ M) {a : ℤ} (h : |a| ≤ M + 1) :
    ∃ d : ℕ, d < 3 ∧ 2 * (a - M * ((d : ℤ) - 1)).natAbs ≤ M := by
  rw [abs_le] at h
  by_cases h1 : 2 * a < -M
  · exact ⟨0, by norm_num, by push_cast; omega⟩
  by_cases h2 : 2 * a ≤ M
  · exact ⟨1, by norm_num, by push_cast; omega⟩
  · exact ⟨2, by norm_num, by push_cast; omega⟩

/-- the nine points come within graph distance `M` of the whole box of radius `M + 1` -/
theorem spot_covers {M : ℕ} (hM : 2 ≤ M) {x y : G} (h : y ∈ box T (M + 1) x) : ∃ k < 9, T.graphDist
  y (spot T M x k) ≤ M := by
  obtain ⟨a, b, h1, h2, rfl⟩ := mem_box.mp h
  obtain ⟨d, hd, h3⟩ := near_axis hM (by exact_mod_cast h1)
  obtain ⟨d', hd', h4⟩ := near_axis hM (by exact_mod_cast h2)
  refine ⟨3 * d' + d, by omega, ?_⟩
  have e1 : (3 * d' + d) % 3 = d := by omega
  have e2 : (3 * d' + d) / 3 % 3 = d' := by omega
  unfold spot
  rw [e1, e2]
  exact (siteDist_vec_vec (T := T) _ _ _ _ _).trans (by omega)

/-- **the literal walk of L1047**: a tour of the bonds which visits nine points about each -/
theorem load_le (hT : SigmaModel.Bg.SupportTour.Stmt.{0}) {M : ℕ} (hM : 4 ≤ M) {P : Finset (G)}
    {J : Finset (EdgeOf G)} (h : Shape T M P J) : T.load M P ≤ 180 * J.card := by
  obtain ⟨hne, rfl, hl⟩ := h
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨p, hlen, hsup⟩ := hT (touchG T M) J e0 he0 (linked_connected ⟨e0, he0⟩ hl)
  have hstep : ∀ i, (p.getVert (i + 1)).1 ∈ box T (2 * M + 2) (p.getVert i).1 := by
    intro i
    rcases lt_or_ge i p.length with h | h
    · exact mem_box_of_touch (p.adj_getVert_succ h).2
    · rw [p.getVert_of_length_le h, p.getVert_of_length_le (h.trans (Nat.le_succ i))]
      exact self_mem_box _ _
  obtain ⟨c, hc1, hc2⟩ := walk_through (K := 4 * M + 2) (by omega)
    (fun k => spot T M (p.getVert (k / 9)).1 (k % 9)) fun k => by
      have hb : (p.getVert ((k + 1) / 9)).1 ∈ box T (2 * M + 2) (p.getVert (k / 9)).1 := by
        rcases (by omega : (k + 1) / 9 = k / 9 ∨ (k + 1) / 9 = k / 9 + 1) with h | h <;> rw [h]
        · exact self_mem_box _ _
        · exact hstep _
      have := box_trans (box_symm (spot_mem M (p.getVert (k / 9)).1 (k % 9)))
        (box_trans hb (spot_mem M (p.getVert ((k + 1) / 9)).1 ((k + 1) % 9)))
      rwa [show M + (2 * M + 2 + M) = 4 * M + 2 by ring] at this
  have hcard : 1 ≤ J.card := Finset.card_pos.mpr ⟨e0, he0⟩
  refine Nat.sInf_le ⟨by omega, c, hc1, fun x hx => ?_⟩
  obtain ⟨e, he, hxe⟩ := mem_ballUnion.mp hx
  have : e ∈ p.support := by rw [← hsup] at he; simpa using he
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp this
  obtain ⟨k, hk, hxk⟩ := spot_covers (by omega) (near_sub_box M _ hxe)
  refine ⟨2 * (4 * M + 2) * (9 * i + k), ?_, ?_⟩
  · have h1 : 9 * i + k ≤ 18 * J.card := by omega
    calc 2 * (4 * M + 2) * (9 * i + k) ≤ (10 * M) * (18 * J.card) := Nat.mul_le_mul (by omega) h1
      _ = M * (180 * J.card) := by ring
  · rw [hc2]
    have e1 : (9 * i + k) / 9 = i := by omega
    have e2 : (9 * i + k) % 9 = k := by omega
    simp only [e1, e2, hi]; exact hxk

noncomputable instance touchG_locallyFinite (T : Periods G) (M : ℕ) : (touchG T M).LocallyFinite :=
  fun a =>
  Set.Finite.fintype (((box T (2 * M + 2) a.1 ×ˢ (Finset.univ : Finset (Fin
    2))).finite_toSet).subset fun b hb => by
    simpa using mem_box_of_touch hb.2)


theorem degree_le (M : ℕ) (a : EdgeOf G) : (touchG T M).degree a ≤ deg M := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (t := box T (2 * M + 2) a.1 ×ˢ Finset.univ) fun b hb => ?_).trans ?_
  · simpa using mem_box_of_touch ((SimpleGraph.mem_neighborFinset _ _ _).mp hb).2
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 2 ((card_box_le (T := T) _ _).trans (Nat.pow_le_pow_left (by omega)
      2))

/-- The sum over connected sets of bonds whose balls contain one site. -/
theorem sum_shapes (hC : SigmaModel.Bg.TourCount.Stmt.{0}) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (hs : (deg M
  : ℝ) ^ 2 * t ≤ 1 / 2)
    (x : G) (Aset : Finset (Finset (EdgeOf G))) (hTS : ∀ J ∈ Aset, J.Nonempty ∧ Linked T M J ∧ x ∈
      ballUnion T M J) :
    ∑ J ∈ Aset, t ^ J.card ≤ 2 * ((deg M : ℝ) ^ 2 * t) := by
  set m := Aset.sup Finset.card with hm
  have hmap : ∀ J ∈ Aset, J.card - 1 ∈ Finset.range m := fun J hJ => by
    have h1 := Finset.le_sup (f := Finset.card) hJ
    have h2 := Finset.card_pos.mpr (hTS J hJ).1
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (geom_le (mul_nonneg (by positivity) ht) hs m)
  obtain ⟨A, hA, hcard⟩ := hC (touchG T M) (deg M) (degree_le (T := T) M) (box T (M + 1) x ×ˢ
    Finset.univ) (j + 1)
  have hsub : Aset.filter (fun J => J.card - 1 = j) ⊆ A := by
    intro J hJ
    obtain ⟨hJT, hj⟩ := Finset.mem_filter.mp hJ
    obtain ⟨h1, h2, h3⟩ := hTS J hJT
    have h4 := Finset.card_pos.mpr h1
    refine (hA J).mpr ⟨by omega, ?_, linked_connected h1 h2⟩
    obtain ⟨e, he, hxe⟩ := mem_ballUnion.mp h3
    refine Finset.not_disjoint_iff.mpr ⟨e, he, ?_⟩
    simpa using box_symm (near_sub_box M e hxe)
  have hR : (box T (M + 1) x ×ˢ (Finset.univ : Finset (Fin 2))).card ≤ deg M := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 2 ((card_box_le (T := T) _ _).trans (Nat.pow_le_pow_left (by omega)
      2))
  have h5 : (Aset.filter (fun J => J.card - 1 = j)).card ≤ (deg M ^ 2) ^ (j + 1) := by
    have hd : 0 < deg M := by unfold deg; positivity
    refine (Finset.card_le_card hsub).trans (hcard.trans ?_)
    refine (Nat.mul_le_mul_right _ hR).trans ?_
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right hd (by omega)
  calc ∑ J ∈ Aset.filter (fun J => J.card - 1 = j), t ^ J.card
      = ∑ J ∈ Aset.filter (fun J => J.card - 1 = j), t ^ (j + 1) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        obtain ⟨hJT, hj⟩ := Finset.mem_filter.mp hJ
        have h4 := Finset.card_pos.mpr (hTS J hJT).1
        congr 1; omega
    _ = ((Aset.filter (fun J => J.card - 1 = j)).card : ℝ) * t ^ (j + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((deg M ^ 2) ^ (j + 1) : ℕ) : ℝ) * t ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (pow_nonneg ht _)
    _ = ((deg M : ℝ) ^ 2 * t) ^ (j + 1) := by push_cast; rw [mul_pow]

theorem weight_le (S : StepGeometry) (h0 : 0 < S.dStar) (h1 : S.dStar < S.c₀ / 16) (hc : S.c₀ ≤ 1)
  {M : ℕ} {u β : ℝ}
    (hu : 0 < u) (hβ : 0 < β) (P : Finset (G)) (J : Finset (EdgeOf G)) (q : Config (G) n) :
    |weight T S M β u P J q| ≤ if Shape T M P J then Real.exp (-(β * (7 / 16 * u ^ 2))) ^ J.card
      else 0 := by
  unfold weight
  by_cases hS : Shape T M P J
  · by_cases hl : ∀ e ∈ J, u < ‖T.diff q e‖
    · rw [ite_eq_left ⟨hS, hl⟩, ite_eq_left hS, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : J.card * (7 / 16 * u ^ 2) ≤ removed T S M u J q := by
        unfold removed
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun e he => ?_) (Finset.sum_nonneg fun e _
          => ?_)
        · have h := hl e he
          nlinarith [mul_pos hu (hu.trans h), mul_nonneg (sub_nonneg.mpr h.le) (hu.trans h).le,
            mul_nonneg (sub_nonneg.mpr h.le) hu.le]
        · split_ifs
          · exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
          · exact le_rfl
      nlinarith
    · rw [ite_eq_right fun h => hl h.2]
      simp only [abs_zero, hS, ite_true]; positivity
  · rw [ite_eq_right fun h => hS h.1]; simp [hS]

/-- **All conditions on the signed weights**, on a torus and on the plane. -/
theorem weight_regular (hT : SigmaModel.Bg.SupportTour.Stmt.{0}) (hC :
  SigmaModel.Bg.TourCount.Stmt.{0})
    (S : StepGeometry) (h0 : 0 < S.dStar) (h1 : S.dStar < S.c₀ / 16) (hc : S.c₀ ≤ 1) {M : ℕ} (hM : 4
      ≤ M) {u β κ : ℝ}
    (hu : 0 < u) (hβ : 0 < β) (hκ1 : κ ≤ 1)
    (hκ : 2 * ((deg M : ℝ) ^ 2 * Real.exp (11520 - β * (7 / 16 * u ^ 2))) ≤ κ) :
    (weight (n := n) T S M β u).IsRegular T M u 64 κ where
  scale_pos := by omega
  measurable := weight_measurable (T := T) S M β u
  isLocal := weight_local (T := T) S M β u
  active := weight_active (T := T) S (by omega) β u
  invariant P J g q := weight_invariant S M β u P J g q
  bound := by
    refine ⟨fun P J => if Shape T M P J then Real.exp (-(β * (7 / 16 * u ^ 2))) ^ J.card else 0,
      fun P J q => by simpa only [Real.norm_eq_abs] using weight_le (T := T) S h0 h1 hc hu hβ P J q,
        fun x Aset hx => le_trans ?_ hκ⟩
    set t := Real.exp (11520 - β * (7 / 16 * u ^ 2)) with ht
    have hterm : ∀ p ∈ Aset, Real.exp (64 * T.load M p.1) * (if Shape T M p.1 p.2 then
        Real.exp (-(β * (7 / 16 * u ^ 2))) ^ p.2.card else 0) ≤ if Shape T M p.1 p.2 then t ^
          p.2.card else 0 := by
      intro p _
      split_ifs with hS
      · rw [ht, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : (T.load M p.1 : ℝ) ≤ 180 * p.2.card := by exact_mod_cast load_le hT hM hS
        nlinarith
      · simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn Prod.snd ((Aset.filter fun p => Shape T M p.1 p.2 : Finset (Finset (G) ×
      Finset (EdgeOf G))) :
        Set (Finset (G) × Finset (EdgeOf G))) := by
      intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2.2.1
      have h2 := (Finset.mem_filter.mp hb).2.2.1
      exact Prod.ext (by rw [h1, h2, hab]) hab
    rw [← Finset.sum_image (f := fun J : Finset (EdgeOf G) => t ^ J.card) hinj]
    refine sum_shapes (T := T) hC M (Real.exp_pos _).le (by linarith) x _ fun J hJ => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hpS, hS⟩ := Finset.mem_filter.mp hp
    exact ⟨hS.1, hS.2.2, hS.2.1 ▸ hx p hpS⟩

end SigmaModel.InitialGeneral
