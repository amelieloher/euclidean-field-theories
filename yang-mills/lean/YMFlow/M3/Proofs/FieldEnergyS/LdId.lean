module

public import YMFlow.M3.Proofs.FieldEnergyS.PiId
public import YMFlow.M3.Proofs.FieldEnergyS.LogDetV
public import YMFlow.M3.Proofs.FieldEnergyS.VertD

/-!
# l.fieldenergy, Part B: the vertices of `-log|det(𝔨_*𝒟(A))|` of order `1`, `2` on `ℤ⁴` (B:41, B:313)

The sums over the surjections in `logDetDerivZ` are written with the products `𝒟_e𝒩` (`ld_one`, `ld_two`), and the
insertion of `u` gives the limits `ldZ1`, `ldZ2` of the coefficients on the tori (`ldZ1_eq`, `ldZ2_eq`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {TT : ℕ+ → Type} {b : ℕ} {G : GaugeCond N T TT}

/-- The term is the product of the factors. -/
theorem logDetTerm_prod {d m : ℕ} (is : Fin d → FLab N) (σ : Fin d → Fin m) (φs : Fin m → GLab N) (U : Field ℤ (SU N)) :
    logDetTerm G.tgZ G.onZ b U is σ φs = ∏ k, logDetFactor G.tgZ G.onZ b U is σ φs k := by
  unfold logDetTerm
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨k, hk⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
    unfold logDetFactor
    refine (tsum_congr fun i => ?_).trans tsum_zero
    unfold gaugeNZ
    rw [if_pos hk, zero_mul]

/-- A factor with the labels of its block. -/
theorem factor_gen {d m p : ℕ} (is : Fin d → FLab N) (σ : Fin d → Fin m) (φs : Fin m → GLab N) (k : Fin m)
    (js : Fin p → FLab N) (hp : (Finset.univ.filter fun r => σ r = k).card = p)
    (hj : ∀ r, is (fiberEnum σ k r) = js (Fin.cast hp r)) (U : Field ℤ (SU N)) :
    logDetFactor G.tgZ G.onZ b U is σ φs k =
      ∑' i : FLab N, gaugeNZ G.tgZ G.onZ b U (φs k) i * gaugeDDerivZ U js i (φs (finRotate m k)) := by
  subst hp
  have e : (fun r => is (fiberEnum σ k r)) = js := funext hj
  unfold logDetFactor
  rw [e]

/-- The trace kernel of a block at the link `l` with the colours `e`. -/
def trB (b : ℕ) (G : GaugeCond N T TT) {p : ℕ} (l : Link ℤ) (e : Fin p → LieIdx N) (φ φ' : GLab N)
    (B : Field ℤ (Lie N)) : ℝ :=
  ∑ β, gaugeNZ G.tgZ G.onZ b (expField B) φ (l, β) * KD (selC e) (l, β) φ' B

theorem block_eq {p : ℕ} (hp : 0 < p) (js : Fin p → FLab N) {l : Link ℤ} (hl : ∀ r, (js r).1 = l) (φ φ' : GLab N)
    (B : Field ℤ (Lie N)) :
    ∑' i : FLab N, gaugeNZ G.tgZ G.onZ b (expField B) φ i * gaugeDDerivZ (expField B) js i φ' =
      trB b G l (fun r => (js r).2) φ φ' B := by
  have hjs : js = fun r => (l, (js r).2) := funext fun r => Prod.ext (hl r) rfl
  rw [tsum_eq_sum (s := linkLabs l) fun i hi => ?_]
  · unfold linkLabs trB
    rw [Finset.sum_product, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun β _ => ?_
    conv_lhs => rw [hjs]
    rfl
  · rw [gaugeDDerivZ_eq_zero_of_ne js i φ' B (r₀ := ⟨0, hp⟩) fun h => hi (Finset.mem_product.2
      ⟨Finset.mem_singleton.2 (h.symm.trans (hl _)), Finset.mem_univ _⟩), mul_zero]

theorem trB_zero {p : ℕ} (l : Link ℤ) (e : Fin p → LieIdx N) (φ : GLab N) {φ' : GLab N} {i : FLab N} (hi : i.1 = l)
    (h : φ' ∉ ends i) (B : Field ℤ (Lie N)) : trB b G l e φ φ' B = 0 :=
  Finset.sum_eq_zero fun β _ => by
    rw [KD_zero _ _ (by rw [ends_congr (i := (l, β)) (j := i) hi.symm]; exact h), mul_zero]

/-! ## One factor -/

theorem const_fiber {d : ℕ} (σ : Fin d → Fin 1) (k : Fin 1) :
    ∃ hp : (Finset.univ.filter fun r => σ r = k).card = d, ∀ r, fiberEnum σ k r = Fin.cast hp r := by
  have h : (Finset.univ.filter fun r => σ r = k) = Finset.univ := Finset.filter_true_of_mem fun r _ => Subsingleton.elim _ _
  have hp : (Finset.univ.filter fun r => σ r = k).card = d := by rw [h, Finset.card_univ, Fintype.card_fin]
  refine ⟨hp, fun r => ?_⟩
  have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.filter fun r => σ r = k) rfl (f := Fin.cast hp)
    (fun x => Finset.mem_filter.2 ⟨Finset.mem_univ _, Subsingleton.elim _ _⟩) (Fin.cast_strictMono hp)
  exact (congrFun h1 r).symm

/-- The trace with one factor. -/
theorem trace_one {d : ℕ} (hd : 0 < d) (is : Fin d → FLab N) (B : Field ℤ (Lie N)) :
    (∑ σ : Fin d → Fin 1, if Function.Surjective σ then ∑' φs : Fin 1 → GLab N,
      logDetTerm G.tgZ G.onZ b (expField B) is σ φs else 0) =
    if ∀ r, (is r).1 = (is ⟨0, hd⟩).1 then ∑ β, DNZ b G (selC fun r => (is r).2) ((is ⟨0, hd⟩).1, β)
      ((is ⟨0, hd⟩).1, β) B else 0 := by
  have hσ : ∀ σ : Fin d → Fin 1, σ = fun _ => 0 := fun σ => funext fun r => Subsingleton.elim _ _
  have hs : Function.Surjective fun _ : Fin d => (0 : Fin 1) := fun k => ⟨⟨0, hd⟩, Subsingleton.elim _ _⟩
  rw [Finset.sum_eq_single (fun _ => 0) (fun σ _ h => absurd (hσ σ) h) (by simp), if_pos hs]
  rw [← (Equiv.funUnique (Fin 1) (GLab N)).symm.tsum_eq]
  obtain ⟨hp, hf⟩ := const_fiber (fun _ : Fin d => (0 : Fin 1)) 0
  have h1 : ∀ φ : GLab N, logDetTerm G.tgZ G.onZ b (expField B) is (fun _ => 0)
      ((Equiv.funUnique (Fin 1) (GLab N)).symm φ) =
      ∑' i : FLab N, gaugeNZ G.tgZ G.onZ b (expField B) φ i * gaugeDDerivZ (expField B) is i φ := fun φ => by
    rw [logDetTerm_prod, Finset.univ_unique, Finset.prod_singleton]
    exact factor_gen is (fun _ => 0) _ 0 is hp (fun r => congrArg is (hf r)) _
  simp only [h1]
  split_ifs with hl
  · set l := (is ⟨0, hd⟩).1
    simp only [block_eq hd is hl]
    rw [tsum_eq_sum (s := ends (is ⟨0, hd⟩)) fun φ hφ => trB_zero _ _ _ rfl hφ _]
    unfold trB DNZ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [ends_congr (i := (l, β)) (j := is ⟨0, hd⟩) rfl]
    exact Finset.sum_congr rfl fun φ _ => mul_comm _ _
  · push Not at hl
    obtain ⟨r, hr⟩ := hl
    refine (tsum_congr fun φ => (tsum_congr fun i => ?_).trans tsum_zero).trans tsum_zero
    by_cases h2 : (is ⟨0, hd⟩).1 = i.1
    · rw [gaugeDDerivZ_eq_zero_of_ne is i φ B (r₀ := r) fun h => hr (h.trans h2.symm), mul_zero]
    · rw [gaugeDDerivZ_eq_zero_of_ne is i φ B (r₀ := ⟨0, hd⟩) h2, mul_zero]

/-! ## Two factors -/

theorem inj_fiber {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Injective σ) (a : Fin d) :
    ∃ _hp : (Finset.univ.filter fun r => σ r = σ a).card = 1, ∀ r, fiberEnum σ (σ a) r = a := by
  have h : (Finset.univ.filter fun r => σ r = σ a) = {a} := by
    ext r; simp [hσ.eq_iff]
  refine ⟨by rw [h]; rfl, fun r => ?_⟩
  have h1 := Finset.orderEmbOfFin_mem (Finset.univ.filter fun r => σ r = σ a) rfl r
  exact hσ (Finset.mem_filter.1 h1).2

/-- A factor with one label. -/
theorem factor_inj {d m : ℕ} (is : Fin d → FLab N) {σ : Fin d → Fin m} (hσ : Function.Injective σ) (a : Fin d)
    (φs : Fin m → GLab N) (B : Field ℤ (Lie N)) :
    logDetFactor G.tgZ G.onZ b (expField B) is σ φs (σ a) =
      trB b G (is a).1 ![(is a).2] (φs (σ a)) (φs (finRotate m (σ a))) B := by
  obtain ⟨hp, hf⟩ := inj_fiber hσ a
  rw [factor_gen is σ φs (σ a) ![is a] hp (fun r => by
    rw [hf r, Subsingleton.elim (Fin.cast hp r) 0]; rfl) _, block_eq one_pos ![is a] (l := (is a).1) (fun r => by
    rw [Subsingleton.elim r 0]; rfl)]
  congr 1
  funext r; rw [Subsingleton.elim r 0]; rfl

theorem inj_two {σ : Fin 2 → Fin 2} (h : σ 0 ≠ σ 1) : Function.Injective σ := fun i j hij => by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

/-- The exchange of the sums in a trace of two products. -/
theorem perm_sum {Φ I : Type} [Fintype I] (S S' : Finset Φ) (n n' : Φ → I → ℝ) (k k' : I → Φ → ℝ) :
    ∑ φ ∈ S', ∑ φ' ∈ S, (∑ β, n φ β * k β φ') * (∑ β', n' φ' β' * k' β' φ) =
      ∑ β, ∑ β', (∑ φ' ∈ S, k β φ' * n' φ' β') * ∑ φ ∈ S', k' β' φ * n φ β := by
  have h1 : ∀ φ φ', (∑ β, n φ β * k β φ') * (∑ β', n' φ' β' * k' β' φ) =
      ∑ β, ∑ β', k β φ' * n' φ' β' * (k' β' φ * n φ β) := fun φ φ' => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => by ring
  have h2 : ∀ β β', (∑ φ' ∈ S, k β φ' * n' φ' β') * ∑ φ ∈ S', k' β' φ * n φ β =
      ∑ φ ∈ S', ∑ φ' ∈ S, k β φ' * n' φ' β' * (k' β' φ * n φ β) := fun β β' => by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  simp only [h1, h2]
  calc _ = ∑ φ ∈ S', ∑ β, ∑ φ' ∈ S, ∑ β', k β φ' * n' φ' β' * (k' β' φ * n φ β) :=
        Finset.sum_congr rfl fun φ _ => Finset.sum_comm
    _ = ∑ φ ∈ S', ∑ β, ∑ β', ∑ φ' ∈ S, k β φ' * n' φ' β' * (k' β' φ * n φ β) :=
        Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ β, ∑ φ ∈ S', ∑ β', ∑ φ' ∈ S, k β φ' * n' φ' β' * (k' β' φ * n φ β) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun β _ => Finset.sum_comm

/-- The surjections of two elements. -/
theorem sum_surj_two (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ σ : Fin 2 → Fin 2, if Function.Surjective σ then f σ else 0) = f ![0, 1] + f ![1, 0] := by
  have hn : ∀ σ : Fin 2 → Fin 2, σ 0 = σ 1 → ¬ Function.Surjective σ := fun σ h hs =>
    absurd ((Finite.injective_iff_surjective.2 hs) h) (by decide)
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv, Equiv.coe_fn_symm_mk]
  rw [if_neg (hn ![0, 0] rfl), if_neg (hn ![1, 1] rfl), if_pos (Finite.injective_iff_surjective.1 (inj_two (by decide))),
    if_pos (Finite.injective_iff_surjective.1 (inj_two (by decide))), zero_add, add_zero]

/-- The trace with two factors at one permutation: the block `a` first. -/
theorem trace_perm (is : Fin 2 → FLab N) (a a' : Fin 2) (B : Field ℤ (Lie N)) :
    ∑' p : GLab N × GLab N, trB b G (is a).1 ![(is a).2] p.1 p.2 B * trB b G (is a').1 ![(is a').2] p.2 p.1 B =
      ∑ β, ∑ β', DNZ b G (selC ![(is a).2]) ((is a).1, β) ((is a').1, β') B *
        DNZ b G (selC ![(is a').2]) ((is a').1, β') ((is a).1, β) B := by
  rw [tsum_eq_sum (s := ends (is a') ×ˢ ends (is a)) fun p hp => ?_]
  · rw [Finset.sum_product]
    have e1 : ∀ a β, ends ((is a).1, β) = ends (is a) := fun a β => ends_congr rfl
    unfold trB DNZ
    simp only [e1]
    exact perm_sum _ _ (fun φ β => gaugeNZ G.tgZ G.onZ b (expField B) φ ((is a).1, β))
      (fun φ β => gaugeNZ G.tgZ G.onZ b (expField B) φ ((is a').1, β))
      (fun β φ => KD (selC ![(is a).2]) ((is a).1, β) φ B) fun β φ => KD (selC ![(is a').2]) ((is a').1, β) φ B
  · rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hp | hp
    · rw [trB_zero (is a').1 _ _ rfl hp, mul_zero]
    · rw [trB_zero (is a).1 _ _ rfl hp, zero_mul]

/-- The term at a permutation. -/
theorem trace_term (is : Fin 2 → FLab N) {σ : Fin 2 → Fin 2} (hσ : Function.Injective σ) {a a' : Fin 2} (h0 : σ a = 0)
    (h1 : σ a' = 1) (B : Field ℤ (Lie N)) : ∑' φs : Fin 2 → GLab N, logDetTerm G.tgZ G.onZ b (expField B) is σ φs =
      ∑' p : GLab N × GLab N, trB b G (is a).1 ![(is a).2] p.1 p.2 B * trB b G (is a').1 ![(is a').2] p.2 p.1 B := by
  have r0 : finRotate 2 0 = 1 := by decide
  have r1 : finRotate 2 1 = 0 := by decide
  rw [← (finTwoArrowEquiv (GLab N)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  set φs := (finTwoArrowEquiv (GLab N)).symm p with hφ
  have p0 : φs 0 = p.1 := rfl
  have p1 : φs 1 = p.2 := rfl
  clear_value φs
  rw [logDetTerm_prod, Fin.prod_univ_two]
  have k0 := factor_inj (G := G) (b := b) is hσ a φs B
  have k1 := factor_inj (G := G) (b := b) is hσ a' φs B
  rw [h0, r0, p0, p1] at k0
  rw [h1, r1, p0, p1] at k1
  rw [k0, k1]

theorem two_swap {I J : Type} [Fintype I] [Fintype J] (F : I → J → ℝ) (F' : J → I → ℝ) :
    (∑ β, ∑ β', F β β' * F' β' β) + (∑ β', ∑ β, F' β' β * F β β') = 2 * ∑ β, ∑ β', F β β' * F' β' β := by
  rw [two_mul, Finset.sum_comm (s := Finset.univ (α := J))]
  simp only [mul_comm]

/-- The trace with two factors. -/
theorem trace_two (is : Fin 2 → FLab N) (B : Field ℤ (Lie N)) :
    (∑ σ : Fin 2 → Fin 2, if Function.Surjective σ then ∑' φs : Fin 2 → GLab N,
      logDetTerm G.tgZ G.onZ b (expField B) is σ φs else 0) =
    2 * ∑ β, ∑ β', DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 1).1, β') B *
        DNZ b G (selC ![(is 1).2]) ((is 1).1, β') ((is 0).1, β) B := by
  have i1 : Function.Injective (![0, 1] : Fin 2 → Fin 2) := inj_two (by decide)
  have i2 : Function.Injective (![1, 0] : Fin 2 → Fin 2) := inj_two (by decide)
  have e1 := (trace_term (G := G) (b := b) is i1 (a := 0) (a' := 1) rfl rfl B).trans (trace_perm is 0 1 B)
  have e2 := (trace_term (G := G) (b := b) is i2 (a := 1) (a' := 0) rfl rfl B).trans (trace_perm is 1 0 B)
  refine (sum_surj_two _).trans ((congrArg₂ (· + ·) e1 e2).trans ?_)
  exact two_swap (fun β β' => DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 1).1, β') B)
    fun β' β => DNZ b G (selC ![(is 1).2]) ((is 1).1, β') ((is 0).1, β) B

/-! ## The vertices -/

theorem ld_one (is : Fin 1 → FLab N) (B : Field ℤ (Lie N)) : logDetDerivZ G.tgZ G.onZ b (expField B) is =
    -∑ β, DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 0).1, β) B := by
  have h := trace_one (G := G) (b := b) one_pos is B
  rw [if_pos fun r => by rw [Subsingleton.elim r ⟨0, one_pos⟩]] at h
  have e : (fun r => (is r).2) = ![(is 0).2] := by funext r; rw [Subsingleton.elim r 0]; rfl
  rw [e] at h
  unfold logDetDerivZ
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, zero_add, Nat.cast_one, div_one, pow_one]
  exact (congrArg (-1 * ·) h).trans (neg_one_mul _)

theorem ld_two (is : Fin 2 → FLab N) (B : Field ℤ (Lie N)) : logDetDerivZ G.tgZ G.onZ b (expField B) is =
    -(if (is 0).1 = (is 1).1 then ∑ β, DNZ b G (selC ![(is 0).2, (is 1).2]) ((is 0).1, β) ((is 0).1, β) B else 0) +
      ∑ β, ∑ β', DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 1).1, β') B *
        DNZ b G (selC ![(is 1).2]) ((is 1).1, β') ((is 0).1, β) B := by
  have h := trace_one (G := G) (b := b) two_pos is B
  have h2 := trace_two (G := G) (b := b) is B
  have e : (fun r => (is r).2) = ![(is 0).2, (is 1).2] := by funext r; fin_cases r <;> rfl
  have e2 : (∀ r, (is r).1 = (is ⟨0, two_pos⟩).1) ↔ (is 0).1 = (is 1).1 :=
    ⟨fun h => (h 1).symm, fun h r => by
      fin_cases r
      · rfl
      · exact h.symm⟩
  rw [e] at h
  simp only [e2] at h
  unfold logDetDerivZ
  rw [Fin.sum_univ_three]
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  rw [if_pos v0, if_neg (by rw [v1]; norm_num), if_neg (by rw [v2]; norm_num)]
  have t1 : ((-1 : ℝ) ^ ((1 : Fin 3) : ℕ) / (((1 : Fin 3) : ℕ) : ℝ)) = -1 := by rw [v1]; norm_num
  have t2 : ((-1 : ℝ) ^ ((2 : Fin 3) : ℕ) / (((2 : Fin 3) : ℕ) : ℝ)) = 1 / 2 := by rw [v2]; norm_num
  rw [t1, t2, zero_add, neg_one_mul]
  congr 1
  · exact congrArg Neg.neg h
  · refine (congrArg (1 / 2 * ·) h2).trans ?_
    ring

/-! ## The insertion -/

section Ins

variable {u : FLab N → ℝ} {δ c : ℝ} {C : ℕ → ℝ}
variable (hb : 0 < b) (htg : G.tgZ.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn (InCoarseZ b) G.tgZ δ c C G.onZ)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ : 0 < δ)
include hb htg hG hN hc H hδ

theorem ldZ1_eq (hu : YMFlow.Lib.Critical.LG u) {n : ℕ} (hn : n ≤ 2) (is : Fin 1 → FLab N) :
    ldZ1 b G (YMFlow.Lib.Critical.lnJ u) n is = YMFlow.Lib.Critical.jZ (fun B => logDetDerivZ G.tgZ G.onZ b (expField B) is) u n := by
  have h1 := fun β => sj_DNZ hb htg hG hN hc H hδ hu (selC ![(is 0).2]) ((is 0).1, β) ((is 0).1, β)
  simp only [ld_one]
  rw [(SJ.sum Finset.univ fun β _ => h1 β).neg.2 n hn, jZ_sum Finset.univ (fun β _ => h1 β) hn]
  unfold ldZ1 QZJ
  exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ => DNZ_eq hb htg hG hN hc H hδ hu _ hn _ _)

theorem ldZ2_eq (hu : YMFlow.Lib.Critical.LG u) {n : ℕ} (hn : n ≤ 2) (is : Fin 2 → FLab N) :
    ldZ2 b G (YMFlow.Lib.Critical.lnJ u) n is = YMFlow.Lib.Critical.jZ (fun B => logDetDerivZ G.tgZ G.onZ b (expField B) is) u n := by
  have h1 := fun {d : ℕ} (e : Fin d → LieIdx N) i j => sj_DNZ hb htg hG hN hc H hδ hu (selC e) i j
  have h2 : ∀ β β', SJ (fun B => DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 1).1, β') B *
      DNZ b G (selC ![(is 1).2]) ((is 1).1, β') ((is 0).1, β) B) u := fun β β' => (h1 _ _ _).mul (h1 _ _ _)
  have h3 : ∀ β, SJ (fun B => ∑ β', DNZ b G (selC ![(is 0).2]) ((is 0).1, β) ((is 1).1, β') B *
      DNZ b G (selC ![(is 1).2]) ((is 1).1, β') ((is 0).1, β) B) u := fun β => SJ.sum Finset.univ fun β' _ => h2 β β'
  have h4 : SJ (fun B => if (is 0).1 = (is 1).1 then
      ∑ β, DNZ b G (selC ![(is 0).2, (is 1).2]) ((is 0).1, β) ((is 0).1, β) B else 0) u := by
    split_ifs
    · exact SJ.sum Finset.univ fun β _ => h1 _ _ _
    · exact SJ.const 0
  simp only [ld_two]
  rw [(h4.neg.1.add (SJ.sum Finset.univ fun β _ => h3 β)).2 n hn, h4.neg.2 n hn, jZ_sum Finset.univ (fun β _ => h3 β) hn]
  unfold ldZ2
  congr 1
  · refine congrArg Neg.neg ?_
    split_ifs
    · rw [jZ_sum Finset.univ (fun β _ => h1 _ _ _) hn]
      exact Finset.sum_congr rfl fun β _ => DNZ_eq hb htg hG hN hc H hδ hu _ hn _ _
    · rw [jZ_const _ hn]; simp
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [jZ_sum Finset.univ (fun β' _ => h2 β β') hn]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [jZ_mul (h1 _ _ _) (h1 _ _ _) hn]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_antidiagonal.1 hq
    unfold QZJ
    rw [DNZ_eq hb htg hG hN hc H hδ hu _ (by omega), DNZ_eq hb htg hG hN hc H hδ hu _ (by omega)]

end Ins

end YMFlow.M3.Proofs.FieldEnergyS
