module

public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.OneStep

/-!
# YMFlow.Lib.Graphs.Graphs01

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Bmoments.Meas`
- `YMFlow.M1.Proofs.Byparts.Count`
- `YMFlow.M1.Proofs.Cycles`
- `YMFlow.M1.Proofs.Data.Count`
- `YMFlow.M1.Proofs.DerivNorm.Count`
- `YMFlow.M1.Proofs.Fe.Count`
- `YMFlow.M1.Proofs.Hinv.LinkPerm`
- `YMFlow.M1.Proofs.Interpolation.Psd`
- `YMFlow.M1.Proofs.PerRule.Count`
- `YMFlow.M1.Proofs.PolyLocal.Tree`
- `YMFlow.M1.Proofs.Rows.Count`
- `YMFlow.M1.Proofs.SmallFine.Meas`
- `YMFlow.M1.Proofs.SmallFine.Prob`
- `YMFlow.M2.Proofs.CriticalField.Weights`
- `YMFlow.M1.Proofs.Byparts.Card`
- `YMFlow.M1.Proofs.Fluctuation.Paths`
- `YMFlow.M1.Proofs.Hessian.Afield`
- `YMFlow.M1.Proofs.Interpolation.Field`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open MeasureTheory
variable {R : Type} [CommRing R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G]

omit [MeasurableInv G] in
theorem measurable_segPos (p : Pt R) (i : Dir) (k : ℕ) :
    Measurable (fun U : Link R → G => segPos U p i k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact ih.mul (measurable_pi_apply _)

theorem measurable_segNeg (p : Pt R) (i : Dir) (k : ℕ) :
    Measurable (fun U : Link R → G => segNeg U p i k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact ih.mul (measurable_pi_apply _).inv

theorem measurable_segProd (p : Pt R) (i : Dir) (t : ℤ) :
    Measurable (fun U : Link R → G => segProd U p i t) := by
  unfold segProd
  split_ifs
  · exact measurable_segPos _ _ _
  · exact measurable_segNeg _ _ _

theorem measurable_pathProd (o : Pt R) (z : Pt ℤ) :
    Measurable (fun U : Link R → G => pathProd U o z) := by
  unfold pathProd
  exact (((measurable_segProd _ _ _).mul (measurable_segProd _ _ _)).mul
    (measurable_segProd _ _ _)).mul (measurable_segProd _ _ _)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem cabs_cast {L : ℕ+} (a : Torus L) :
    ((CoordAbs.cabs a : ℕ) : ℝ) = |((ZMod.valMinAbs a : ℤ) : ℝ)| := by
  show (((ZMod.valMinAbs a).natAbs : ℕ) : ℝ) = _
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem exp_pdist_le_prod {L : ℕ+} {c : ℝ} (hc : 0 < c) (x y : Pt (Torus L)) :
    Real.exp (-(c * (pdist x y : ℝ))) ≤
      ∏ i : Dir, Real.exp (-(c / 4 * (CoordAbs.cabs (x i - y i) : ℝ))) := by
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h4 : ∑ i : Dir, (CoordAbs.cabs (x i - y i) : ℝ) ≤ 4 * (pdist x y : ℝ) := by
    have : ∑ i : Dir, CoordAbs.cabs (x i - y i) ≤ 4 * pdist x y := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset Dir)
        (fun i => CoordAbs.cabs (x i - y i)) (pdist x y)
        (fun i _ => Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ i))
      simpa [mul_comm] using this
    exact_mod_cast this
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  nlinarith

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {M : Type} [AddCommGroup M]

/-- `(δG)(x,k) = Σ_j (G(x,k,j) - G(x-e_j,k,j))`. -/
def dG (G : Pt ℤ → Dir → Dir → M) (x : Pt ℤ) (k : Dir) : M :=
  ∑ j : Dir, (G x k j - G (x - unit j) k j)

/-- Alternating three-index fields. -/
def Alt (G : Pt ℤ → Dir → Dir → M) : Prop :=
  (∀ y i j, G y i j = -G y j i) ∧ ∀ y i, G y i i = 0

theorem sum_alt [Module ℝ M] (f : Dir → Dir → M) (h : ∀ k j, f k j = -f j k) :
    ∑ k, ∑ j, f k j = 0 := by
  have h1 : ∑ k, ∑ j, f k j = -∑ k, ∑ j, f k j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h j k
  have h2 : (2 : ℝ) • ∑ k, ∑ j, f k j = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem divergence_dG [Module ℝ M] (G : Pt ℤ → Dir → Dir → M) (hG : Alt G) (x : Pt ℤ) :
    divergence (fun e : Link ℤ => dG G e.1 e.2) x = 0 := by
  unfold divergence dG
  have e1 : ∀ k : Dir, (∑ j : Dir, (G (x - unit k) k j - G (x - unit k - unit j) k j)) -
      (∑ j : Dir, (G x k j - G (x - unit j) k j)) =
      ∑ j : Dir, (G (x - unit k) k j + G (x - unit j) k j) +
        ∑ j : Dir, (-G (x - unit k - unit j) k j - G x k j) := by
    intro k
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by abel
  simp only [e1, Finset.sum_add_distrib]
  have s1 : ∑ k : Dir, ∑ j : Dir, G (x - unit j) k j =
      -∑ k : Dir, ∑ j : Dir, G (x - unit k) k j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hG.1 _ _ _
  have s2 : ∑ k : Dir, ∑ j : Dir, G (x - unit k - unit j) k j = 0 :=
    sum_alt _ fun k j => by rw [hG.1 _ k j, sub_right_comm]
  have s3 : ∑ k : Dir, ∑ j : Dir, G x k j = 0 := sum_alt _ fun k j => hG.1 _ _ _
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, s1, s2, s3]
  simp

/-- The alternating field of a plaquette field. -/
def altOf (F : Plaq ℤ → M) (y : Pt ℤ) (i j : Dir) : M :=
  if h : i < j then F (y, ⟨(i, j), h⟩) else if h : j < i then -F (y, ⟨(j, i), h⟩) else 0

theorem sum_pairs (f : {ij : Dir × Dir // ij.1 < ij.2} → M) :
    ∑ q, f q = ∑ i, ∑ j, if h : i < j then f ⟨(i, j), h⟩ else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0)]
  set f' : Dir × Dir → M := fun ij => if h : ij.1 < ij.2 then f ⟨ij, h⟩ else 0 with hf'
  have h1 : ∑ q, f q = ∑ q : {ij : Dir × Dir // ij.1 < ij.2}, f' q.1 :=
    Finset.sum_congr rfl fun q _ => by simp [hf', q.2]
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun ij : Dir × Dir => ij.1 < ij.2)
    (by simp) f']
  exact Finset.sum_filter_of_ne fun ij _ h => by
    by_contra hc; exact h (by simp [hf', hc])

/-- The candidate plaquettes through the link `(x,k)`. -/
def basePl (x : Pt ℤ) (q : Fin 3 × {ij : Dir × Dir // ij.1 < ij.2}) : Plaq ℤ :=
  (x - ![0, unit q.2.1.1, unit q.2.1.2] q.1, q.2)

theorem unit_inj_of_ne {i j : Dir} (h : i ≠ j) : (unit i : Pt ℤ) ≠ unit j := fun h' => by
  have := congrFun h' i; simp [unit, h] at this

theorem sum_Ioc_pred (f : ℤ → M) (u v : ℤ) (h : v < u → f u = 0) :
    ∑ t ∈ Finset.Ioc (u - 1) v, f t = f u + ∑ t ∈ Finset.Ioc u v, f t := by
  by_cases huv : u ≤ v
  · have : Finset.Ioc (u - 1) v = insert u (Finset.Ioc u v) := by
      ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
  · have h1 : Finset.Ioc (u - 1) v = ∅ := by
      ext t; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    have h2 : Finset.Ioc u v = ∅ := by
      ext t; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, h (by omega)]; simp

theorem sum_Ioc_tele_nat (f : ℤ → M) (u : ℤ) (n : ℕ) :
    ∑ t ∈ Finset.Ioc u (u + n), (f t - f (t - 1)) = f (u + n) - f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Finset.Ioc u (u + ((n + 1 : ℕ) : ℤ)) = insert (u + ((n + 1 : ℕ) : ℤ)) (Finset.Ioc u (u + n)) := by
      ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), ih]
    push_cast
    rw [show u + (n + 1 : ℤ) - 1 = u + n by ring]
    abel

theorem sum_Ioc_tele (f : ℤ → M) (u v : ℤ) (hv : f v = 0) (hu : v ≤ u → f u = 0) :
    ∑ t ∈ Finset.Ioc u v, (f t - f (t - 1)) = - f u := by
  by_cases huv : u ≤ v
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = u + n := ⟨(v - u).toNat, by omega⟩
    rw [sum_Ioc_tele_nat, hv]; simp
  · have h2 : Finset.Ioc u v = ∅ := by
      ext t; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [h2, hu (by omega)]; simp

/-- The link `(x,k)` has both endpoints in the box `[a,b]`. -/
def LIn (a b x : Pt ℤ) (k : Dir) : Prop := ∀ m, a m ≤ x m ∧ x m + (unit k : Pt ℤ) m ≤ b m

/-- The plaquette `(y,i,j)` has all four vertices in the box `[a,b]`. -/
def PIn (a b y : Pt ℤ) (i j : Dir) : Prop :=
  ∀ m, a m ≤ y m ∧ y m + (unit i : Pt ℤ) m + (unit j : Pt ℤ) m ≤ b m

/-- The sum of `A` over the line above `y` in the direction `s` (zero below the box). -/
noncomputable def gS (A : Field ℤ M) (a b : Pt ℤ) (s : Dir) (y : Pt ℤ) (i : Dir) : M :=
  if a s ≤ y s then ∑ t ∈ Finset.Ioc (y s) (b s), A (Function.update y s t, i) else 0

/-- The alternating field used in the sweep. -/
noncomputable def GS (A : Field ℤ M) (a b : Pt ℤ) (s : Dir) (y : Pt ℤ) (i j : Dir) : M :=
  if i = s then (if j = s then 0 else gS A a b s y j)
  else if j = s then -gS A a b s y i else 0

theorem alt_GS (A : Field ℤ M) (a b : Pt ℤ) (s : Dir) : Alt (GS A a b s) := by
  refine ⟨fun y i j => ?_, fun y i => by by_cases h : i = s <;> simp [GS, h]⟩
  by_cases hi : i = s <;> by_cases hj : j = s <;> simp [GS, hi, hj]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {M : Type} [AddCommGroup M]
variable {A : Field ℤ M} {a b : Pt ℤ} {s k : Dir}

theorem dG_ne (hk : k ≠ s) (x : Pt ℤ) :
    dG (GS A a b s) x k = gS A a b s (x - unit s) k - gS A a b s x k := by
  unfold dG
  rw [Finset.sum_eq_single s]
  · simp [GS, hk]
    abel
  · intro j _ hj; simp [GS, hk, hj]
  · simp

theorem dG_self (x : Pt ℤ) : dG (GS A a b s) x s =
    ∑ j ∈ Finset.univ.erase s, (gS A a b s x j - gS A a b s (x - unit j) j) := by
  unfold dG
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [GS, if_true, sub_self, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [Finset.ne_of_mem_erase hj]

theorem PIn_mono {a b b' : Pt ℤ} (hb : ∀ m, b' m ≤ b m) {y : Pt ℤ} {i j : Dir}
    (h : PIn a b' y i j) : PIn a b y i j := fun m => ⟨(h m).1, (h m).2.trans (hb m)⟩

theorem divergence_sub (A B : Field ℤ M) (x : Pt ℤ) :
    divergence (fun e => A e - B e) x = divergence A x - divergence B x := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => sub_sub_sub_comm _ _ _ _

theorem dG_add (G H : Pt ℤ → Dir → Dir → M) (x : Pt ℤ) (k : Dir) :
    dG (fun y i j => G y i j + H y i j) x k = dG G x k + dG H x k := by
  unfold dG
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_sub_add_comm _ _ _ _

theorem altOf_eq {G : Pt ℤ → Dir → Dir → M} (hG : Alt G) :
    altOf (fun p : Plaq ℤ => G p.1 p.2.1.1 p.2.1.2) = G := by
  funext y i j
  unfold altOf
  rcases lt_trichotomy i j with h | h | h
  · simp [h]
  · subst h; simp [hG.2]
  · simp [h, not_lt.mpr h.le, hG.1 y i j]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem sdiam_le_of_forall {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {T : Finset (Link R)}
    {m : ℕ} (h : ∀ e ∈ T, ∀ e' ∈ T, ldist e e' ≤ m) : sdiam T ≤ m :=
  Finset.sup_le fun _ hee => h _ (Finset.mem_product.1 hee).1 _ (Finset.mem_product.1 hee).2

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open scoped ENNReal NNReal
variable {N : ℕ}

/-- `ballLinks ρ` has `4 (2ρ+1)⁴` links. -/
theorem card_ballLinks (ρ : ℕ) : (ballLinks ρ).card = (2 * ρ + 1) ^ 4 * 4 := by
  simp only [ballLinks, Finset.card_product, Fintype.card_piFinset, Int.card_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  omega

/-- Every link of `X` has its base point within distance `d(X)` of the origin. -/
theorem subset_ballLinks (X : Finset (Link ℤ)) : X ⊆ ballLinks (dOrigin X) := by
  intro e he
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true]
  intro i
  have h1 : CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i) ≤ pdist e.1 0 :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
  have h2 : pdist e.1 0 ≤ X.sup fun e => pdist e.1 0 := Finset.le_sup (f := fun e => pdist e.1 0) he
  have h3 : (X.sup fun e => pdist e.1 0) ≤ dOrigin X := le_max_right _ _
  have h4 : Int.natAbs (e.1 i) ≤ dOrigin X := by
    have : CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i) = Int.natAbs (e.1 i) := by
      simp [CoordAbs.cabs]
    omega
  rcases Int.natAbs_eq (e.1 i) with h | h <;> constructor <;> omega

/-- `|X| ≤ 4 (2 d(X) + 1)⁴`. -/
theorem card_le_ball (X : Finset (Link ℤ)) :
    (X.card : ℝ) ≤ 4 * (2 * (dOrigin X : ℝ) + 1) ^ 4 := by
  have h := Finset.card_le_card (subset_ballLinks X)
  rw [card_ballLinks] at h
  have h' : (X.card : ℝ) ≤ (((2 * dOrigin X + 1) ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- A power of `|X|` is at most a constant times `exp(c d(X))`, for `c > 0`. -/
theorem card_pow_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) (X : Finset (Link ℤ)) :
    (X.card : ℝ) ^ k ≤
      64 ^ k * (4 * k).factorial * Real.exp c / c ^ (4 * k) * Real.exp (c * dOrigin X) := by
  set d : ℝ := (dOrigin X : ℝ) with hd_def
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ≤ 64 * (d + 1) ^ 4 := by
    have h2 : (2 * d + 1) ^ 4 ≤ (2 * (d + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h3 := card_le_ball X
    rw [← hd_def] at h3
    calc (X.card : ℝ) ≤ 4 * (2 * d + 1) ^ 4 := h3
      _ ≤ 4 * (2 * (d + 1)) ^ 4 := by linarith
      _ = 64 * (d + 1) ^ 4 := by ring
  have h3 : (X.card : ℝ) ^ k ≤ 64 ^ k * (d + 1) ^ (4 * k) := by
    calc (X.card : ℝ) ^ k ≤ (64 * (d + 1) ^ 4) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
      _ = 64 ^ k * (d + 1) ^ (4 * k) := by rw [mul_pow, ← pow_mul]
  have h4 : (c * (d + 1)) ^ (4 * k) / (4 * k).factorial ≤ Real.exp (c * (d + 1)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hc4 : 0 < c ^ (4 * k) := pow_pos hc _
  have hf : (0 : ℝ) < (4 * k).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h6 : (d + 1) ^ (4 * k) ≤ (4 * k).factorial * Real.exp (c * (d + 1)) / c ^ (4 * k) := by
    rw [le_div_iff₀ hc4]
    rw [div_le_iff₀ hf, mul_pow] at h4
    linarith
  have h7 : Real.exp (c * (d + 1)) = Real.exp c * Real.exp (c * d) := by
    rw [← Real.exp_add]
    ring_nf
  calc (X.card : ℝ) ^ k ≤ 64 ^ k * (d + 1) ^ (4 * k) := h3
    _ ≤ 64 ^ k * ((4 * k).factorial * Real.exp (c * (d + 1)) / c ^ (4 * k)) := by gcongr
    _ = _ := by rw [h7]; ring

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

/-- The one-dimensional sum `Σ_{n∈ℤ} e^{-c|n|}`. -/
noncomputable def B1 (c : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-(c * |(n : ℝ)|))

theorem summable_B1 {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable fun n : ℕ => Real.exp (-c * n) := by
    have := (Real.summable_exp_nat_mul_iff (a := -c)).mpr (by linarith)
    simpa [mul_comm] using this
  have e : ∀ n : ℕ, Real.exp (-(c * |((n : ℤ) : ℝ)|)) = Real.exp (-c * n) := fun n => by
    simp [abs_of_nonneg, neg_mul]
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def, e] using h
  · simpa [Function.comp_def, abs_neg] using h.congr fun n => by simp [neg_mul]

theorem sum_inj_le {L : ℕ+} {c : ℝ} (hc : 0 < c) (φ : Torus L → ℤ) (hφ : Function.Injective φ) :
    ∑ t : Torus L, Real.exp (-(c * |((φ t : ℤ) : ℝ)|)) ≤ B1 c := by
  classical
  rw [← Finset.sum_image (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) (s := Finset.univ)
    (g := φ) (fun a _ b _ hab => hφ hab)]
  exact (summable_B1 hc).sum_le_tsum _ fun n _ => (Real.exp_pos _).le

/-- `Σ_y e^{-c|x-y|} ≤ B1(c/4)⁴` over the second point. -/
theorem sum_pdist_right_le {L : ℕ+} {c : ℝ} (hc : 0 < c) (x : Pt (Torus L)) :
    ∑ y : Pt (Torus L), Real.exp (-(c * (pdist x y : ℝ))) ≤ B1 (c / 4) ^ 4 := by
  classical
  refine (Finset.sum_le_sum fun y _ => exp_pdist_le_prod hc x y).trans ?_
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset (Torus L)) (ι := Dir)
    (fun (i : Dir) (t : Torus L) => Real.exp (-(c / 4 * (CoordAbs.cabs (x i - t) : ℝ))))
  rw [Fintype.piFinset_univ] at h2
  refine le_trans (le_of_eq h2) ?_
  refine (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun t _ => (Real.exp_pos _).le)
    (fun i _ => ?_) : _ ≤ ∏ _i : Dir, B1 (c / 4)).trans (le_of_eq (by simp))
  simp_rw [cabs_cast]
  exact sum_inj_le (by positivity) (fun t => ZMod.valMinAbs (x i - t))
    fun t t' h => sub_right_injective (ZMod.valMinAbs_inj.mp h)

/-- `Σ_x e^{-c|x-y|} ≤ B1(c/4)⁴` over the first point. -/
theorem sum_pdist_left_le {L : ℕ+} {c : ℝ} (hc : 0 < c) (y : Pt (Torus L)) :
    ∑ x : Pt (Torus L), Real.exp (-(c * (pdist x y : ℝ))) ≤ B1 (c / 4) ^ 4 := by
  classical
  refine (Finset.sum_le_sum fun x _ => exp_pdist_le_prod hc x y).trans ?_
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset (Torus L)) (ι := Dir)
    (fun (i : Dir) (t : Torus L) => Real.exp (-(c / 4 * (CoordAbs.cabs (t - y i) : ℝ))))
  rw [Fintype.piFinset_univ] at h2
  refine le_trans (le_of_eq h2) ?_
  refine (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun t _ => (Real.exp_pos _).le)
    (fun i _ => ?_) : _ ≤ ∏ _i : Dir, B1 (c / 4)).trans (le_of_eq (by simp))
  simp_rw [cabs_cast]
  exact sum_inj_le (by positivity) (fun t => ZMod.valMinAbs (t - y i))
    fun t t' h => sub_left_injective (ZMod.valMinAbs_inj.mp h)

/-- `Σ_{e'} e^{-c|e-e'|} ≤ 4 B1(c/4)⁴`. -/
theorem sum_ldist_le {L : ℕ+} {c : ℝ} (hc : 0 < c) (e : Link (Torus L)) :
    ∑ e' : Link (Torus L), Real.exp (-(c * (ldist e e' : ℝ))) ≤ 4 * B1 (c / 4) ^ 4 := by
  rw [Fintype.sum_prod_type]
  simp only [ldist, Finset.sum_const, Finset.card_univ]
  calc ∑ x : Pt (Torus L), Fintype.card Dir • Real.exp (-(c * (pdist e.1 x : ℝ)))
      = 4 * ∑ x : Pt (Torus L), Real.exp (-(c * (pdist e.1 x : ℝ))) := by
        rw [Finset.mul_sum]; simp [Dir]
    _ ≤ 4 * B1 (c / 4) ^ 4 := by linarith [sum_pdist_right_le hc e.1]

/-- The tail: `Σ_{|e-e'| ≥ R} e^{-c|e-e'|} ≤ e^{-cR/2} 4 B1(c/8)⁴`. -/
theorem sum_ldist_tail_le {L : ℕ+} {c : ℝ} (hc : 0 < c) (e : Link (Torus L)) (R : ℝ) :
    ∑ e' : Link (Torus L), (if R ≤ ldist e e' then Real.exp (-(c * (ldist e e' : ℝ))) else 0) ≤
      Real.exp (-(c / 2 * R)) * (4 * B1 (c / 2 / 4) ^ 4) := by
  have h1 : ∀ e' : Link (Torus L),
      (if R ≤ ldist e e' then Real.exp (-(c * (ldist e e' : ℝ))) else 0) ≤
        Real.exp (-(c / 2 * R)) * Real.exp (-(c / 2 * (ldist e e' : ℝ))) := by
    intro e'
    split_ifs with h
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    · positivity
  refine (Finset.sum_le_sum fun e' _ => h1 e').trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_ldist_le (by positivity) e) (Real.exp_pos _).le

/-- Column sums of a kernel bounded by `C e^{-c|e - bf|}`. -/
theorem colsum_le {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {c C : ℝ} (hc : 0 < c)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (hJ : ∀ e f, |J e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ))))
    (f : Link (Torus Lc)) : ∑ e : Link (Torus Lf), |J e f| ≤ 4 * |C| * B1 (c / 4) ^ 4 := by
  have h1 : ∀ e : Link (Torus Lf), |J e f| ≤
      |C| * Real.exp (-(c * (pdist e.1 (coarsePt h f.1) : ℝ))) := fun e =>
    (hJ e f).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  rw [Fintype.sum_prod_type]
  calc ∑ x : Pt (Torus Lf), ∑ i : Dir, |J (x, i) f|
      ≤ ∑ x : Pt (Torus Lf), ∑ i : Dir, |C| * Real.exp (-(c * (pdist x (coarsePt h f.1) : ℝ))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => h1 (x, i)
    _ = 4 * (|C| * ∑ x : Pt (Torus Lf), Real.exp (-(c * (pdist x (coarsePt h f.1) : ℝ)))) := by
        simp [Finset.sum_const, Finset.mul_sum, Dir]
    _ ≤ 4 * (|C| * B1 (c / 4) ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_pdist_left_le hc _)
          (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem B1_nonneg (c : ℝ) : 0 ≤ B1 c := tsum_nonneg fun _ => (Real.exp_pos _).le

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

variable {R : Type} [CommRing R]

theorem sgn_mul_self (Θ : Sym R) (k : Dir) : Θ.sgn k * Θ.sgn k = 1 := by
  unfold Sym.sgn
  split_ifs <;> simp

theorem apply_injective (Θ : Sym R) : Function.Injective Θ.apply := by
  intro x y h
  funext i
  have h1 := congrFun h (Θ.perm i)
  simp only [Sym.apply, add_left_inj, Equiv.symm_apply_apply] at h1
  have := congrArg (fun z => Θ.sgn (Θ.perm i) * z) h1
  simpa [← mul_assoc, sgn_mul_self] using this

theorem applyLink_fst_injective (Θ : Sym R) :
    Function.Injective fun e : Link R => (Θ.applyLink e).1 := by
  intro e e' h
  simp only [Sym.applyLink] at h
  have hj : Θ.perm e.2 = Θ.perm e'.2 := by
    have := congrArg Prod.snd h
    split_ifs at this <;> simpa using this
  have h2 : e.2 = e'.2 := Θ.perm.injective hj
  obtain ⟨x, i⟩ := e
  obtain ⟨x', i'⟩ := e'
  simp only at h2
  subst h2
  have hx : Θ.apply x = Θ.apply x' := by
    have := congrArg Prod.fst h
    by_cases hf : Θ.flip (Θ.perm i) = true
    · simpa [hf] using this
    · simpa [hf] using this
  exact Prod.ext (apply_injective Θ hx) rfl

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
open scoped Matrix
variable {N : ℕ} {ε : ℝ}

theorem gammaT_tree_left (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) {e : Link (Torus Lf)}
    (he : inTreeT p.b e) (e' : Link (Torus Lf)) : gammaT p Lc Lf K e e' = 0 := by
  unfold gammaT
  rw [dif_neg]
  exact fun h => h.1 he

theorem gammaT_tree_right (p : BlockParams) (Lc Lf : ℕ+) (K : Kern) (e : Link (Torus Lf))
    {e' : Link (Torus Lf)} (he : inTreeT p.b e') : gammaT p Lc Lf K e e' = 0 := by
  unfold gammaT
  rw [dif_neg]
  exact fun h => h.2 he

theorem gamma_tree_left {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    {e : Link (Torus (F.side m))} (he : inTreeT K.b e) (e' : Link (Torus (F.side m))) :
    F.GammaL m hm1 e e' = 0 :=
  gammaT_tree_left _ _ _ _ he e'

theorem gamma_tree_right {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (e : Link (Torus (F.side m))) {e' : Link (Torus (F.side m))} (he : inTreeT K.b e') :
    F.GammaL m hm1 e e' = 0 :=
  gammaT_tree_right _ _ _ _ e he

theorem JL_tree {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) {e : Link (Torus (F.side m))}
    (he : inTreeT K.b e) : F.JL m hm1 B e = 0 := by
  unfold Flow.JL jmapT
  refine Finset.sum_eq_zero fun f _ => ?_
  have : ∑ e', gammaT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e e' *
      TbT K.params (F.side (m + 1)) (F.side m) f e' = 0 :=
    Finset.sum_eq_zero fun e' _ => by rw [gammaT_tree_left _ _ _ _ he, zero_mul]
  rw [this, zero_smul]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

theorem natAbs_le_dOrigin (X : Finset (Link ℤ)) (e : Link ℤ) (he : e ∈ X) (i : Dir) :
    (e.1 i).natAbs ≤ dOrigin X := by
  have h1 : pdist e.1 0 ≤ X.sup fun e => pdist e.1 0 := Finset.le_sup (f := fun e => pdist e.1 0) he
  have h2 : (e.1 i).natAbs ≤ pdist e.1 0 := by
    unfold pdist
    have := Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    simpa [CoordAbs.cabs] using this
  exact h2.trans (h1.trans (le_max_right _ _))

theorem card_le_dOrigin (X : Finset (Link ℤ)) : X.card ≤ 4 * (2 * dOrigin X + 1) ^ 4 := by
  set d : ℕ := dOrigin X
  let B : Finset (Link ℤ) :=
    Fintype.piFinset (fun _ : Dir => Finset.Icc (-(d : ℤ)) d) ×ˢ (Finset.univ : Finset Dir)
  have hsub : X ⊆ B := by
    intro e he
    simp only [B, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
    intro i
    have := natAbs_le_dOrigin X e he i
    omega
  have hB : B.card = (2 * d + 1) ^ 4 * 4 := by
    simp only [B, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Finset.card_univ,
      Finset.prod_const, Fintype.card_fin]
    have : ((d : ℤ) + 1 - -(d : ℤ)).toNat = 2 * d + 1 := by omega
    rw [this]
  calc X.card ≤ B.card := Finset.card_le_card hsub
    _ = _ := by rw [hB]; ring

theorem pow_le_mul_exp {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, ((4 * (2 * d + 1) ^ 4 : ℕ) : ℝ) ^ m ≤ K * Real.exp (c * d) := by
  set A : ℝ := max (2 / c) 1
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨4 ^ m * (A ^ (4 * m) * ((4 * m).factorial * Real.exp 1)), by positivity, fun d => ?_⟩
  have h1 : (2 * (d : ℝ) + 1) ≤ A * (c * d + 1) := by
    have : 2 * (d : ℝ) ≤ A * (c * d) := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have : 2 / c ≤ A := le_max_left _ _
      calc 2 * (d : ℝ) = (2 / c) * (c * d) := by field_simp
        _ ≤ A * (c * d) := mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : (1 : ℝ) ≤ A := le_max_right _ _
    nlinarith
  have h3 : (c * d + 1) ^ (4 * m) ≤ (4 * m).factorial * (Real.exp 1 * Real.exp (c * d)) := by
    have := Real.pow_div_factorial_le_exp (c * d + 1) (by positivity) (4 * m)
    rw [Real.exp_add, div_le_iff₀ (by positivity)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  push_cast
  calc ((4 : ℝ) * (2 * d + 1) ^ 4) ^ m = 4 ^ m * (2 * (d : ℝ) + 1) ^ (4 * m) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ 4 ^ m * (A * (c * d + 1)) ^ (4 * m) := by
        gcongr
    _ = 4 ^ m * (A ^ (4 * m) * (c * d + 1) ^ (4 * m)) := by rw [mul_pow]
    _ ≤ 4 ^ m * (A ^ (4 * m) * ((4 * m).factorial * (Real.exp 1 * Real.exp (c * d)))) := by
        gcongr
    _ = _ := by ring

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

/-- The residue modulo `b` of a coordinate is the same before and after the reduction modulo a
multiple `L` of `b`, taking the representative in `{0,…,L-1}`. -/
theorem lift_proj_emod {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : ℤ) :
    (((x : Torus L).val : ℤ)) % (b : ℤ) = x % (b : ℤ) := by
  rw [ZMod.val_intCast]
  exact Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hb)

theorem coarsePt_zero {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) :
    coarsePt h (0 : Pt (Torus Lc)) = 0 := by
  funext i
  simp [coarsePt]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

theorem natAbs_valMinAbs_cast_le {n : ℕ} [NeZero n] (z : ℤ) :
    (ZMod.valMinAbs (z : ZMod n)).natAbs ≤ z.natAbs := by
  have h1 := ZMod.natAbs_valMinAbs_le (z : ZMod n)
  by_cases h : z * 2 ∈ Set.Ioc (-(n : ℤ)) n
  · have := (ZMod.valMinAbs_spec (z : ZMod n) z).2 ⟨rfl, h⟩
    rw [this]
  · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
    omega

/-- A set of links whose base points have all coordinates, relative to those of a link `e₀`, in a set
`T` of at most `2d + 1` values has at most `4 (2d+1)⁴` links. -/
theorem card_le_of_pdist {R : Type} [CommRing R] [CoordAbs R] [DecidableEq R]
    (hT : ∀ d : ℕ, ∃ T : Finset R, T.card ≤ 2 * d + 1 ∧ ∀ r : R, CoordAbs.cabs r ≤ d → r ∈ T)
    (S : Finset (Link R)) : S.card ≤ 4 * (2 * sdiam S + 1) ^ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  obtain ⟨T, hTc, hTm⟩ := hT (sdiam S)
  have hsub : S ⊆ Fintype.piFinset (fun k : Dir => T.image (fun t => e₀.1 k + t)) ×ˢ Finset.univ := by
    intro e he
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
    intro k
    refine Finset.mem_image.2 ⟨e.1 k - e₀.1 k, hTm _ ?_, by ring⟩
    have h1 : ldist e e₀ ≤ sdiam S := by
      unfold sdiam
      exact Finset.le_sup (f := fun ee : Link R × Link R => ldist ee.1 ee.2) (b := (e, e₀))
        (Finset.mem_product.2 ⟨he, he₀⟩)
    have h2 : CoordAbs.cabs (e.1 k - e₀.1 k) ≤ ldist e e₀ :=
      Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - e₀.1 i)) (Finset.mem_univ k)
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin]
  have : ∀ k : Dir, (T.image (fun t => e₀.1 k + t)).card ≤ 2 * sdiam S + 1 :=
    fun k => Finset.card_image_le.trans hTc
  calc _ ≤ (∏ _k : Dir, (2 * sdiam S + 1)) * 4 :=
        Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun k _ => this k)
    _ = _ := by simp [mul_comm]

theorem exists_T_int (d : ℕ) :
    ∃ T : Finset ℤ, T.card ≤ 2 * d + 1 ∧ ∀ r : ℤ, CoordAbs.cabs r ≤ d → r ∈ T := by
  refine ⟨Finset.Icc (-(d : ℤ)) d, by simp; omega, fun r hr => ?_⟩
  simp only [CoordAbs.cabs] at hr
  simp only [Finset.mem_Icc]
  omega

theorem card_le_sdiam_int (S : Finset (Link ℤ)) : S.card ≤ 4 * (2 * sdiam S + 1) ^ 4 :=
  card_le_of_pdist exists_T_int S

theorem dOrigin_ge_sdiam (Y : Finset (Link ℤ)) : sdiam Y ≤ dOrigin Y := le_max_left _ _

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem measurable_gPrime (S : EventSetting F m hm1 c₁ χ₀ D) (x : Pt (Torus (F.side m))) :
    Measurable (fun p : Field (Torus (F.side m)) (SU N) × Field (Torus (F.side (m + 1))) (SU N) =>
      S.gPrime p.1 p.2 x) := by
  unfold EventSetting.gPrime
  exact (((measurable_pi_apply _).comp (S.g_meas.comp measurable_snd))).mul
    ((measurable_pathProd _ _).comp measurable_fst)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ}

theorem card_corner (Lf : ℕ+) (z : Pt (Torus Lf)) (d : ℕ) (Pr : Pt (Torus Lf) → Prop)
    [DecidablePred Pr] (hPr : ∀ x, Pr x → ∀ α, (x α - z α).val < d) :
    (Finset.univ.filter Pr).card ≤ d ^ 4 := by
  classical
  have hsub : (Finset.univ.filter Pr) ⊆
      Finset.univ.image (fun k : Dir → Fin d => fun α => z α + ((k α : ℕ) : Torus Lf)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_image.2 ⟨fun α => ⟨(x α - z α).val, hPr x hx.2 α⟩, Finset.mem_univ _, ?_⟩
    funext α
    simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

theorem card_of_fst {L : ℕ+} (Pr : Pt (Torus L) → Prop) [DecidablePred Pr]
    (Ps : Finset (Plaq (Torus L))) (h : ∀ p ∈ Ps, Pr p.1) :
    Ps.card ≤ (Finset.univ.filter Pr).card * 16 := by
  classical
  have hsub : Ps ⊆ (Finset.univ.filter Pr) ×ˢ
      (Finset.univ : Finset {ij : Dir × Dir // ij.1 < ij.2}) := fun p hp =>
    Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h p hp⟩, Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul le_rfl ((Fintype.card_subtype_le _).trans (by simp))

theorem card_of_fst_link {L : ℕ+} (Pr : Pt (Torus L) → Prop) [DecidablePred Pr]
    (Es : Finset (Link (Torus L))) (h : ∀ e ∈ Es, Pr e.1) :
    Es.card ≤ (Finset.univ.filter Pr).card * 4 := by
  classical
  have hsub : Es ⊆ (Finset.univ.filter Pr) ×ˢ (Finset.univ : Finset Dir) := fun e he =>
    Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h e he⟩, Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ]
  simp

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open scoped ENNReal NNReal Topology
open Filter
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem card_le_ball_CriticalField (X : Finset (Link ℤ)) : (X.card : ℝ) ≤ 64 * (1 + (dOrigin X : ℝ)) ^ 4 := by
  have h := Finset.card_le_card (subset_ballLinks X)
  rw [card_ballLinks] at h
  have h' : (X.card : ℝ) ≤ (((2 * dOrigin X + 1) ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hd : (0 : ℝ) ≤ dOrigin X := Nat.cast_nonneg _
  have h2 : (2 * (dOrigin X : ℝ) + 1) ^ 4 ≤ (2 * (1 + (dOrigin X : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : (2 * (1 + (dOrigin X : ℝ))) ^ 4 = 16 * (1 + (dOrigin X : ℝ)) ^ 4 := by ring
  linarith

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem B1_le {c : ℝ} (hc : 0 < c) : B1 c ≤ 2 + 2 / c := by
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeo : HasSum (fun n : ℕ => Real.exp (-c) ^ n) (1 - Real.exp (-c))⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  have hq2 : (1 - Real.exp (-c))⁻¹ ≤ 1 + 1 / c := by
    have h1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
    have h2 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (-c) * (1 + c) ≤ 1 := by nlinarith
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    have : (1 + 1 / c)⁻¹ = c / (1 + c) := by field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hpos : ∀ n : ℕ, Real.exp (-(c * |((n : ℤ) : ℝ)|)) = Real.exp (-c) ^ n := fun n => by
    have : |((n : ℤ) : ℝ)| = n := by simp
    rw [this, ← Real.exp_nat_mul]
    congr 1; ring
  have hneg : ∀ n : ℕ, Real.exp (-(c * |(Int.cast (-((n : ℤ) + 1)) : ℝ)|)) ≤ Real.exp (-c) ^ n := fun n => by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : |(Int.cast (-((n : ℤ) + 1)) : ℝ)| = n + 1 := by
      push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
    rw [this]; nlinarith
  have hs1 : Summable fun n : ℕ => Real.exp (-(c * |((n : ℤ) : ℝ)|)) := by
    simp_rw [hpos]; exact hgeo.summable
  have hs2 : Summable fun n : ℕ => Real.exp (-(c * |(Int.cast (-((n : ℤ) + 1)) : ℝ)|)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hneg hgeo.summable
  unfold B1
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-(c * |(n : ℝ)|))) hs1 hs2]
  have e1 : ∑' n : ℕ, Real.exp (-(c * |((n : ℤ) : ℝ)|)) = (1 - Real.exp (-c))⁻¹ := by
    simp_rw [hpos]; exact hgeo.tsum_eq
  have e2 : ∑' n : ℕ, Real.exp (-(c * |(Int.cast (-((n : ℤ) + 1)) : ℝ)|)) ≤ (1 - Real.exp (-c))⁻¹ :=
    (hs2.tsum_le_tsum hneg hgeo.summable).trans hgeo.tsum_eq.le
  have : 2 + 2 / c = 2 * (1 + 1 / c) := by ring
  linarith

/-- A sum of `a` over the links within distance `r` of `e₀`. -/
theorem sum_near_le {L : ℕ+} (P : Link (Torus L) → Prop) [DecidablePred P] (e₀ : Link (Torus L))
    {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hP : ∀ e, P e → (ldist e₀ e : ℝ) ≤ r) :
    ∑ e, (if P e then a else 0) ≤ a * (Real.exp 1 * (4 * (2 + 8 * r) ^ 4)) := by
  have h1 : ∀ e, (if P e then a else 0) ≤
      a * Real.exp 1 * Real.exp (-((1 / r) * (ldist e₀ e : ℝ))) := fun e => by
    split_ifs with he
    · have : -((1 / r) * (ldist e₀ e : ℝ)) ≥ -1 := by
        have := hP e he
        rw [ge_iff_le, neg_le_neg_iff, one_div, inv_mul_le_iff₀ hr]; linarith
      have h2 : 1 ≤ Real.exp 1 * Real.exp (-((1 / r) * (ldist e₀ e : ℝ))) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      nlinarith
    · positivity
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.mul_sum]
  have h3 := sum_ldist_le (c := 1 / r) (by positivity) e₀
  have h4 := B1_le (c := 1 / r / 4) (by positivity)
  have h5 : 2 + 2 / (1 / r / 4) = 2 + 8 * r := by field_simp; ring
  rw [h5] at h4
  have h6 : B1 (1 / r / 4) ^ 4 ≤ (2 + 8 * r) ^ 4 :=
    pow_le_pow_left₀ (B1_nonneg _) h4 4
  have h7 : 0 ≤ a * Real.exp 1 := by positivity
  calc a * Real.exp 1 * ∑ e, Real.exp (-((1 / r) * (ldist e₀ e : ℝ)))
      ≤ a * Real.exp 1 * (4 * (2 + 8 * r) ^ 4) :=
        mul_le_mul_of_nonneg_left (h3.trans (by linarith)) h7
    _ = _ := by ring

theorem inTree_shift (b : ℕ) (e : Link ℤ) (v : Pt ℤ) :
    inTree b (e.1 + coarseZ b v, e.2) ↔ inTree b e := by
  unfold inTree
  simp only [Pi.add_apply, coarseZ, Int.add_mul_emod_self_left]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The transformed field `U' = g'(U,V) U`. -/
abbrev Up (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Field (Torus (F.side m)) (SU N) := gaugeAct (S.gPrime U V) U

theorem Afld_of_not_cells (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (e : Link (Torus (F.side m)))
    (h : ¬ LinkOfCellsT (F.side_succ hm1) S.o S.RY e) : S.Afld U V e = 0 := by
  unfold EventSetting.Afld
  rw [if_neg h]

theorem Afld_of_lt (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (e : Link (Torus (F.side m)))
    (he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e) (h : absSU (Up S U V e) < c₁) :
    S.Afld U V e = S.s⁻¹ • logSU (Up S U V e) := by
  unfold EventSetting.Afld
  rw [if_pos he, if_pos h]

theorem Afld_of_ge (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) (e : Link (Torus (F.side m)))
    (he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e) (h : ¬ absSU (Up S U V e) < c₁) :
    S.Afld U V e = S.s⁻¹ • S.Xstar := by
  unfold EventSetting.Afld
  rw [if_pos he, if_neg h]

open Classical in
theorem norm_Afld_lt (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (h : S.chi U V ≠ 0) (e : Link (Torus (F.side m))) :
    ‖S.Afld U V e‖ < 2 * Real.log (F.βs m) ^ (2 * D + 7) := by
  have hp : 0 < Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_pos_of_pos hL _
  by_cases he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · unfold EventSetting.chi at h
    have h1 := (Finset.prod_ne_zero_iff.1 h) e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have : 2 ≤ ‖S.Afld U V e‖ / Real.log (F.βs m) ^ (2 * D + 7) := by
      rw [le_div_iff₀ hp]; linarith
    exact h1 (hχ.2.2.2 _ this)
  · rw [Afld_of_not_cells S U V e he, norm_zero]
    linarith

theorem exp_Afld (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hs : 0 < S.s) (hbig : 2 * Real.log (F.βs m) ^ (2 * D + 7) < S.s⁻¹)
    (hX : ‖S.Xstar‖ = 1)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (h : S.chi U V ≠ 0) (e : Link (Torus (F.side m)))
    (he : LinkOfCellsT (F.side_succ hm1) S.o S.RY e) :
    absSU (Up S U V e) < c₁ ∧ expSU (S.s • S.Afld U V e) = Up S U V e := by
  have hlt : absSU (Up S U V e) < c₁ := by
    by_contra hge
    have h1 := Afld_of_ge S U V e he hge
    have h2 := norm_Afld_lt S hχ hL U V h e
    rw [h1, norm_smul, hX, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)] at h2
    linarith
  refine ⟨hlt, ?_⟩
  rw [Afld_of_lt S U V e he hlt, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  exact (hc.2.2.1 _ hlt).2.1

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ}

/-- `fieldOfCoord` as a continuous linear map. -/
def Tcl (N : ℕ) (L : ℕ+) :
    EuclideanSpace ℝ (Link (Torus L) × LieIdx N) →L[ℝ] Field (Torus L) (Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fieldOfCoord
      map_add' := fun x y => by
        funext e
        simp [fieldOfCoord, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext e
        simp [fieldOfCoord, Finset.smul_sum, mul_smul] }

theorem Tcl_apply {L : ℕ+} (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) :
    Tcl N L x = fieldOfCoord x := rfl

theorem Tcl_single {L : ℕ+} (e : Link (Torus L)) (a : LieIdx N) :
    Tcl N L (EuclideanSpace.single (e, a) 1) = atLink e (lieBasis N a) := by
  funext e'
  rw [Tcl_apply]
  by_cases h : e' = e
  · subst h
    simp [fieldOfCoord, atLink]
  · simp [fieldOfCoord, atLink, h]

end YMFlow.Lib.Graphs
