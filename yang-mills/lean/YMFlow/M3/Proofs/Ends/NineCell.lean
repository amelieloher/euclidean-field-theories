module

public import YMFlow.M3.Proofs.Ends.NineSum
public import YMFlow.M3.Proofs.Ends.Site

/-!
# l.ends, helper: the condition (c) of l.twovertices for the nine-slot vertices (B:632-645)

At `t = 0` the kernel `Ξ` maps the constant fields to themselves and the first moments of `Ξ(i,·)` about `i` against the constant fields vanish. So the
sum over a cell of a nine-slot vertex against constant fields is that of the vertex `V` (`cell_one`), which is zero by the inversion, and it is zero
with the factor `(centre of the slots - centre of the retained labels)_k` (`cell_mom`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

section Core

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ}

/-- The coefficient of `t⁰`. -/
@[expose] def z0 (x : T3) : T3 := (x 0) • (1 : T3)

theorem z0_apply (x : T3) : z0 x 0 = x 0 := by unfold z0; rw [T3.smul_apply, T3.one_apply0, mul_one]

theorem z0_mul (x y : T3) : z0 (x * y) = z0 x * z0 y := by
  unfold z0; rw [smT, one_mul, smul_smul, T3.mul_apply0]

theorem n3_z0 (x : T3) : n3 (z0 x) ≤ n3 x := by
  unfold z0 n3
  simp only [T3.smul_apply, T3.one_apply0, T3.one_apply1, T3.one_apply2, mul_one, mul_zero, abs_zero, add_zero]
  linarith [abs_nonneg (x 1), abs_nonneg (x 2)]

theorem z0_prod {ι : Type} (s : Finset ι) (f : ι → T3) : z0 (∏ i ∈ s, f i) = ∏ i ∈ s, z0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; unfold z0; rw [T3.one_apply0, one_smul]
  | insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, z0_mul, ih]

theorem prod_smT {ι : Type} (s : Finset ι) (a : ι → ℝ) (f : ι → T3) : ∏ i ∈ s, a i • f i = (∏ i ∈ s, a i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, one_smul]
  | insert i s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, Finset.prod_insert h, ih, smT, mTs, smul_smul]

/-- A function of the configurations which does not change under the translations. -/
@[expose] def Sh {I : Type} (dS : SiteData S) (D : (I → S × LieIdx N) → T3) : Prop := ∀ u g, D (fun r => (dS.shift u (g r).1, (g r).2)) = D g

theorem Sh.inv {I : Type} [Fintype I] [DecidableEq I] {D : (I → S × LieIdx N) → T3} (h : Sh dS D) : Inv dS D := fun u s =>
  Finset.sum_congr rfl fun α _ => h u fun r => (s r, α r)

theorem Cv.z0 {I : Type} [Fintype I] [DecidableEq I] {V : (I → S × LieIdx N) → T3} (h : Cv X dS V) : Sh dS fun g => z0 (V g) := fun u g => by
  refine congrArg (fun a : ℝ => a • (1 : T3)) ?_
  rw [h u (fun r => (g r).1) fun r => (g r).2, T3.finset_sum_apply, Finset.sum_eq_single fun r => (g r).2]
  · rw [T3.mul_apply0, T3.prod_zero, Finset.prod_eq_one, one_mul]
    exact fun r _ => (eM_zero X u _ _ _).trans (if_pos rfl)
  · intro β _ hβ
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hβ
    rw [T3.mul_apply0, T3.prod_zero, Finset.prod_eq_zero (Finset.mem_univ r), zero_mul]
    exact (eM_zero X u _ _ _).trans (if_neg hr)
  · exact fun q => absurd (Finset.mem_univ _) q

/-- Three labels. -/
@[expose] def e3 (P : Type) : (Fin 3 → P) ≃ (P × P) × P where
  toFun a := ((a 0, a 1), a 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv a := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

theorem tsum3 {P : Type} {f : Fin 3 → P → T3} (h : ∀ r, Sm (f r)) : ∑' a : Fin 3 → P, ∏ r, f r (a r) = ∏ r, ∑' p, f r p := by
  have h1 := YMFlow.Lib.Ward.tsum_mul_T3 (h 0) (h 1)
  have h2 := YMFlow.Lib.Ward.tsum_mul_T3 h1.1 (h 2)
  rw [Fin.prod_univ_three, ← h1.2, ← h2.2, ← (e3 P).tsum_eq]
  exact tsum_congr fun a => Fin.prod_univ_three _

/-- **The cell at a retained label and the cell at a slot.** -/
theorem cell_core (hS : StOk N dS cp) {c : ℝ} (hc : 0 < c) {K K' : ℕ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') {V : (Fin 3 → S × LieIdx N) → T3}
    {L : Fin 3 → (Fin 2 → S × LieIdx N) → T3} (hV : Fd dS c K A V) (hL : ∀ r, Ln dS c K' A' (L r)) (iV : Sh dS V) (iL : ∀ r, Sh dS (L r)) :
    Dn dS (dvx V L) ∧ cs cp (.inr 0) (dvx V L) = cs cp 0 fun i => V i * ∏ r, ∑' a, L r ![i r, a] := by
  have hd : Dn dS (dvx V L) := by
    refine ⟨Sh.inv fun u g => ?_, c, hc, _, _, by positivity, fd_dress hc.le hA hA' hV hL⟩
    unfold dvx
    refine congrArg₂ (· * ·) (iV u fun r => g (.inl r)) (Finset.prod_congr rfl fun r _ => ?_)
    refine Eq.trans (congrArg (L r) ?_) (iL r u ![g (.inl r), g (.inr r)])
    funext i; fin_cases i <;> rfl
  refine ⟨hd, ?_⟩
  rw [hd.move hS (.inr 0) (.inl 0), (cs_iter (hd.sc hS (.inl 0))).2]
  refine cs_congr fun i _ => ?_
  obtain ⟨B, hB, hz⟩ := exp_slot N dS hS.wt (half_pos hc)
  obtain ⟨C, hC, hCe⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc) K'
  have hs : ∀ r, Sm fun a => L r ![i r, a] := fun r => by
    set x := dS.pos (i r).1 with hx
    refine Sm.of_le ((hz x).1.mul_left (A' * ((1 + enorm4 x) ^ K' * ((1 + enorm4 x) ^ K' * C)))) fun a => (hL r (i r) a).trans ?_
    set y := dS.pos a.1 with hy
    have x0 := enorm4_nonneg x
    have y0 := enorm4_nonneg y
    have d0 := enorm4_nonneg (y - x)
    have hyx : 1 + enorm4 y ≤ (1 + enorm4 x) * (1 + enorm4 (y - x)) := by
      have := tri4 y x 0
      rw [sub_zero, sub_zero] at this
      nlinarith [mul_nonneg x0 d0]
    have h1 : (1 + enorm4 y) ^ K' ≤ (1 + enorm4 x) ^ K' * (C * Real.exp (c / 2 * enorm4 (y - x))) :=
      (pow_le_pow_left₀ (by positivity) hyx K').trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hCe _ d0) (by positivity))
    show A' * ((1 + enorm4 x) * (1 + enorm4 y)) ^ K' * Real.exp (-(c * enorm4 (x - y))) ≤
      A' * ((1 + enorm4 x) ^ K' * ((1 + enorm4 x) ^ K' * C)) * Real.exp (-(c / 2 * enorm4 (y - x)))
    rw [YMFlow.Lib.Misc.enorm4_sub_comm y x, mul_pow]
    have h2 : Real.exp (-(c * enorm4 (y - x))) = Real.exp (-(c / 2 * enorm4 (y - x))) * Real.exp (-(c / 2 * enorm4 (y - x))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (c / 2 * enorm4 (y - x)) * Real.exp (-(c / 2 * enorm4 (y - x))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2]
    calc _ ≤ A' * ((1 + enorm4 x) ^ K' * ((1 + enorm4 x) ^ K' * (C * Real.exp (c / 2 * enorm4 (y - x))))) *
          (Real.exp (-(c / 2 * enorm4 (y - x))) * Real.exp (-(c / 2 * enorm4 (y - x)))) := by gcongr
      _ = A' * ((1 + enorm4 x) ^ K' * ((1 + enorm4 x) ^ K' * C)) * Real.exp (-(c / 2 * enorm4 (y - x))) *
          (Real.exp (c / 2 * enorm4 (y - x)) * Real.exp (-(c / 2 * enorm4 (y - x)))) := by ring
      _ = _ := by rw [h3, mul_one]
  rw [← tsum3 hs]
  have hs3 : Sm fun a : Fin 3 → S × LieIdx N => ∏ r, L r ![i r, a r] := by
    have h := (YMFlow.Lib.Ward.tsum_mul_T3 (YMFlow.Lib.Ward.tsum_mul_T3 (hs 0) (hs 1)).1 (hs 2)).1.comp_inj (e3 (S × LieIdx N)).injective
    exact (congrArg Sm (funext fun a => Fin.prod_univ_three _)).mpr h
  rw [← hs3.summable.tsum_mul_left (V i)]
  rfl

end Core

variable {N : ℕ} {X : Lie N} {b : ℕ} {V : (Fin 3 → JLab N) → T3} {L : (Fin 2 → JLab N) → T3}

/-- The constant field `|e|v_{dir e}` at a joint label. -/
@[expose] def lv (b : ℕ) (v : Option Dir → Lie N) (q : JLab N) : ℝ := jlen b q.1 * inner ℝ (lieBasis N q.2) (v (some (jdir q.1)))

theorem cfgsum_c9 {p : (Fin 9 → JSlot N) → ℝ} (hp : ∀ c, p c ≠ 0 → dc9 c ≠ 0) (v : Fin 3 → Option Dir → Lie N)
    (hs : Sc (jCellPt b) (.inr 0) fun h : Fin 3 ⊕ Fin 3 → JLab N => (p (c9 h) * ∏ a, lv b (v a) (h (.inr a))) • z0 (dvx V (fun _ => L) h)) :
    cellSum0 (k := 6) b (w9 V L) p v =
      (cs (jCellPt b) (.inr 0) fun h : Fin 3 ⊕ Fin 3 → JLab N => (p (c9 h) * ∏ a, lv b (v a) (h (.inr a))) • z0 (dvx V (fun _ => L) h)) 0 := by
  let f := cellSum0Summand (k := 6) b (w9 V L) p v
  let κ : {h : Fin 3 ⊕ Fin 3 → JLab N // jCellPt b (h (.inr 0)).1 = 0} → Fin 9 → JSlot N := fun h => c9 h.1
  have hκ : Function.Injective κ := fun g g' e => Subtype.ext (c9_inj e)
  have hr : Function.support f ⊆ Set.range κ := fun c hc => by
    have hc' : (if sCellPt b (c 0).1 = 0 then p c * w9 V L c 0 * _ else 0) ≠ 0 := hc
    split_ifs at hc' with h0
    swap
    · exact absurd rfl hc'
    have p1 : p c ≠ 0 := fun q => hc' (by rw [q, zero_mul, zero_mul])
    have v1 : w9 V L c ≠ 0 := fun q => hc' (by rw [q]; show p c * 0 * _ = 0; rw [mul_zero, zero_mul])
    obtain ⟨h, rfl⟩ := w9_supp v1 (hp c p1)
    exact ⟨⟨h, h0⟩, rfl⟩
  have e1 : cellSum0 (k := 6) b (w9 V L) p v = ∑' g, f (κ g) := (hκ.tsum_eq hr).symm
  rw [e1, cs_eq, T3.tsum_apply (Sm.summable hs)]
  refine tsum_congr fun h => ?_
  have h0 : sCellPt b ((κ h) 0).1 = 0 := h.2
  show (if sCellPt b ((κ h) 0).1 = 0 then p (κ h) * w9 V L (κ h) 0 * _ else 0) = _
  rw [if_pos h0]
  show _ = (p (c9 h.1) * ∏ a, lv b (v a) (h.1 (.inr a))) * z0 (dvx V (fun _ => L) h.1) 0
  rw [z0_apply, ← w9_c9]
  show p (c9 h.1) * w9 V L (c9 h.1) 0 * ∏ a : Fin 3, lv b (v a) (h.1 (.inr a)) = p (c9 h.1) * _ * w9 V L (c9 h.1) 0
  ring

/-- **The kernel reproduces the constant fields and has vanishing first moments against them**, at `t = 0` (B:451-468). -/
structure Rep (b : ℕ) (L : (Fin 2 → JLab N) → T3) : Prop where
  one : ∀ (v : Option Dir → Lie N) (i : JLab N), ∑' a, lv b v a • z0 (L ![i, a]) = lv b v i • (1 : T3)
  mom : ∀ (v : Option Dir → Lie N) (k : Dir) (i : JLab N),
    ∑' a : JLab N, (((jointLinkSites b).pos i.1 k - (jointLinkSites b).pos a.1 k) * lv b v a) • z0 (L ![i, a]) = 0

theorem lv_le (hb : 0 < b) (v : Option Dir → Lie N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : JLab N, |lv b v q| ≤ B := by
  refine ⟨∑ d : Dir, ‖v (some d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun q => ?_⟩
  have h1 : |jlen b q.1| ≤ 1 := by
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rcases q with ⟨e | e, α⟩
    · show |(b : ℝ)⁻¹| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hb'
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
  have h2 : |inner ℝ (lieBasis N q.2) (v (some (jdir q.1)))| ≤ ‖v (some (jdir q.1))‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(lieBasis N).orthonormal.1 q.2, one_mul]
  unfold lv
  rw [abs_mul]
  refine (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact Finset.single_le_sum (f := fun d : Dir => ‖v (some d)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (jdir q.1))

theorem lv_shift (v : Option Dir → Lie N) (u : Pt ℤ) (q : JLab N) : lv b v ((jointLinkSites b).shift u q.1, q.2) = lv b v q := by
  rcases q with ⟨e | e, α⟩ <;> rfl

/-- The kernel with a factor. -/
theorem ln_fac {dS : SiteData JLink} {c : ℝ} {K' M : ℕ} {A' B : ℝ} (hL : Ln dS c K' A' L) {φ : JLab N → JLab N → ℝ}
    (hφ : ∀ p q, |φ p q| ≤ B * ((1 + enorm4 (dS.pos p.1)) * (1 + enorm4 (dS.pos q.1))) ^ M) :
    Ln dS c (K' + M) (A' * B) fun g => φ (g 0) (g 1) • z0 (L g) := fun p q => by
  show n3 (φ p q • z0 (L ![p, q])) ≤ _
  rw [n3_smul]
  have h := mul_le_mul (hφ p q) ((n3_z0 _).trans (hL p q)) (n3_nonneg _) ((abs_nonneg _).trans (hφ p q))
  refine h.trans (le_of_eq ?_)
  rw [pow_add]; ring

/-- The vertex with constant fields at the slots, in a cell. -/
@[expose] def cell3 (b : ℕ) (V : (Fin 3 → JLab N) → T3) (v : Fin 3 → Option Dir → Lie N) : T3 :=
  cs (jCellPt b) (0 : Fin 3) fun i => z0 (V i) * ∏ r, (lv b (v r) (i r) • (1 : T3))

section Cells

variable (hb : 0 < b) (hV : Vx X (jointLinkSites b) V) (hL : Vx X (jointLinkSites b) L) (hR : Rep b L)

include hb hV hL in
/-- The kernels with bounded factors `φ_r`. -/
theorem cell_fac (φ : Fin 3 → JLab N → JLab N → ℝ) {B : ℝ} {M : ℕ} (hB : 0 ≤ B)
    (hφ : ∀ r p q, |φ r p q| ≤ B * ((1 + enorm4 ((jointLinkSites b).pos p.1)) * (1 + enorm4 ((jointLinkSites b).pos q.1))) ^ M)
    (hs : ∀ r u p q, φ r ((jointLinkSites b).shift u p.1, p.2) ((jointLinkSites b).shift u q.1, q.2) = φ r p q) :
    Dn (jointLinkSites b) (fun h => (∏ r, φ r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) ∧
      cs (jCellPt b) (.inr 0) (fun h => (∏ r, φ r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) =
        cs (jCellPt b) 0 fun i => z0 (V i) * ∏ r, ∑' a, φ r (i r) a • z0 (L ![i r, a]) := by
  obtain ⟨c₁, hc₁, K₁, A₁, hA₁, h₁⟩ := hV.fd
  obtain ⟨c₂, hc₂, K₂, A₂, hA₂, h₂⟩ := hL.ln2
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hv : Fd (jointLinkSites b) (min c₁ c₂) K₁ A₁ fun g => z0 (V g) := fun g r s =>
    (n3_z0 _).trans (h₁.weak hA₁ (min_le_left _ _) le_rfl le_rfl g r s)
  have hl := fun r => ln_fac (h₂.weak hA₂ (min_le_right c₁ c₂)) (hφ r)
  have hsl : ∀ r, Sh (jointLinkSites b) fun g : Fin 2 → JLab N => φ r (g 0) (g 1) • z0 (L g) := fun r u g =>
    congrArg₂ (fun (a : ℝ) (y : T3) => a • y) (hs r u (g 0) (g 1)) (hL.cv.z0 u g)
  have h := cell_core (stOk_joint hb) hc hA₁ (mul_nonneg hA₂ hB) hv hl hV.cv.z0 hsl
  have e : (fun h : Fin 3 ⊕ Fin 3 → JLab N => (∏ r, φ r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) =
      dvx (fun g => z0 (V g)) fun r g => φ r (g 0) (g 1) • z0 (L g) := by
    funext h
    unfold dvx
    rw [z0_mul, z0_prod]
    show _ = _ * ∏ r, φ r (h (.inl r)) (h (.inr r)) • z0 (L ![h (.inl r), h (.inr r)])
    rw [prod_smT, mTs]
  rw [e]
  exact ⟨h.1, h.2⟩

include hb hV hL hR in
theorem cell_one (v : Fin 3 → Option Dir → Lie N) (h0 : cell3 b V v 0 = 0) : cellSum0 (k := 6) b (w9 V L) dc9 v = 0 := by
  obtain ⟨B, hB, hl⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, ∀ q : JLab N, |lv b (v r) q| ≤ B := by
    choose B h0 h using fun r => lv_le hb (v r)
    exact ⟨∑ r, B r, Finset.sum_nonneg fun r _ => h0 r, fun r q =>
      (h r q).trans (Finset.single_le_sum (f := B) (fun r _ => h0 r) (Finset.mem_univ r))⟩
  have h := cell_fac hb hV hL (fun r _ q => lv b (v r) q) (M := 0) hB (fun r p q => by rw [pow_zero, mul_one]; exact hl r q)
    fun r u p q => lv_shift (v r) u q
  have e : (fun h : Fin 3 ⊕ Fin 3 → JLab N => (dc9 (c9 h) * ∏ a, lv b (v a) (h (.inr a))) • z0 (dvx V (fun _ => L) h)) =
      fun h => (∏ r, lv b (v r) (h (.inr r))) • z0 (dvx V (fun _ => L) h) := funext fun h => by rw [dc9_c9, one_mul]
  rw [cfgsum_c9 (fun _ h => h) v (by rw [e]; exact h.1.sc (stOk_joint hb) _), e, h.2]
  simp only [hR.one]
  exact h0

/-- The centre of the slots minus the centre of the retained labels. -/
@[expose] def mo9 (b : ℕ) (k : Dir) (c : Fin 9 → JSlot N) : ℝ :=
  (1 / 3 : ℝ) * (((jointSiteSites b).pos (c 3).1 k - (jointSiteSites b).pos (c 0).1 k) +
    ((jointSiteSites b).pos (c 4).1 k - (jointSiteSites b).pos (c 1).1 k) + ((jointSiteSites b).pos (c 5).1 k - (jointSiteSites b).pos (c 2).1 k))

include hb hV hL hR in
theorem cell_mom (v : Fin 3 → Option Dir → Lie N) (k : Dir) : cellSum0 (k := 6) b (w9 V L) (fun c => dc9 c * mo9 b k c) v = 0 := by
  obtain ⟨B, hB, hl⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, ∀ q : JLab N, |lv b (v r) q| ≤ B := by
    choose B h0 h using fun r => lv_le hb (v r)
    exact ⟨∑ r, B r, Finset.sum_nonneg fun r _ => h0 r, fun r q =>
      (h r q).trans (Finset.single_le_sum (f := B) (fun r _ => h0 r) (Finset.mem_univ r))⟩
  let φ : Fin 3 → Fin 3 → JLab N → JLab N → ℝ := fun r' r p q =>
    (if r = r' then (jointLinkSites b).pos p.1 k - (jointLinkSites b).pos q.1 k else 1) * lv b (v r) q
  have hφ : ∀ r' r p q, |φ r' r p q| ≤ B * ((1 + enorm4 ((jointLinkSites b).pos p.1)) * (1 + enorm4 ((jointLinkSites b).pos q.1))) ^ 1 := fun r' r p q => by
    have x0 := enorm4_nonneg ((jointLinkSites b).pos p.1)
    have y0 := enorm4_nonneg ((jointLinkSites b).pos q.1)
    have h1 : |if r = r' then (jointLinkSites b).pos p.1 k - (jointLinkSites b).pos q.1 k else 1| ≤
        (1 + enorm4 ((jointLinkSites b).pos p.1)) * (1 + enorm4 ((jointLinkSites b).pos q.1)) := by
      split_ifs
      · refine (abs_sub _ _).trans ?_
        have a1 := YMFlow.Lib.Misc.abs_le_enorm4 ((jointLinkSites b).pos p.1) k
        have a2 := YMFlow.Lib.Misc.abs_le_enorm4 ((jointLinkSites b).pos q.1) k
        nlinarith [mul_nonneg x0 y0]
      · rw [abs_one]; nlinarith [mul_nonneg x0 y0]
    rw [pow_one, abs_mul, mul_comm]
    exact mul_le_mul (hl r q) h1 (abs_nonneg _) hB
  have hsh : ∀ r' r u p q, φ r' r ((jointLinkSites b).shift u p.1, p.2) ((jointLinkSites b).shift u q.1, q.2) = φ r' r p q := fun r' r u p q => by
    show (if r = r' then (jointLinkSites b).pos ((jointLinkSites b).shift u p.1) k - (jointLinkSites b).pos ((jointLinkSites b).shift u q.1) k else 1) * _ = _
    rw [(sok_jointLink hb).pos, (sok_jointLink hb).pos, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact congrArg _ (lv_shift (v r) u q)
  have h := fun r' => cell_fac hb hV hL (φ r') hB (hφ r') (hsh r')
  have hz : ∀ r', cs (jCellPt b) (.inr 0) (fun h => (∏ r, φ r' r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) = 0 := fun r' => by
    rw [(h r').2]
    have z : ∀ i : Fin 3 → JLab N, z0 (V i) * ∏ r, ∑' a, φ r' r (i r) a • z0 (L ![i r, a]) = 0 := fun i => by
      rw [Finset.prod_eq_zero (Finset.mem_univ r'), mul_zero]
      refine (tsum_congr fun a => ?_).trans (hR.mom (v r') k (i r'))
      show ((if r' = r' then _ else 1) * _) • _ = _
      rw [if_pos rfl]
    simp only [z]
    unfold cs
    simp
  have e : (fun h : Fin 3 ⊕ Fin 3 → JLab N => ((dc9 (c9 h) * mo9 b k (c9 h)) * ∏ a, lv b (v a) (h (.inr a))) • z0 (dvx V (fun _ => L) h)) =
      fun h => (1 / 3 : ℝ) • (((∏ r, φ 0 r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h) +
        (∏ r, φ 1 r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) + (∏ r, φ 2 r (h (.inl r)) (h (.inr r))) • z0 (dvx V (fun _ => L) h)) := by
    funext h
    rw [dc9_c9, one_mul, ← add_smul, ← add_smul, smul_smul]
    refine congrArg (fun a : ℝ => a • z0 (dvx V (fun _ => L) h)) ?_
    simp only [Fin.prod_univ_three, φ]
    show (1 / 3 : ℝ) * (((jointLinkSites b).pos (h (.inl 0)).1 k - (jointLinkSites b).pos (h (.inr 0)).1 k) +
      ((jointLinkSites b).pos (h (.inl 1)).1 k - (jointLinkSites b).pos (h (.inr 1)).1 k) +
      ((jointLinkSites b).pos (h (.inl 2)).1 k - (jointLinkSites b).pos (h (.inr 2)).1 k)) * _ = _
    simp only [Fin.isValue, if_true, if_false, one_ne_zero, zero_ne_one, Fin.reduceEq]
    ring
  have hd := (((h 0).1.add (h 1).1).add (h 2).1).const (1 / 3 : ℝ)
  have hS := stOk_joint (N := N) hb
  rw [cfgsum_c9 (p := fun c => dc9 c * mo9 b k c) (fun c h => left_ne_zero_of_mul h) v (by rw [e]; exact hd.sc hS _), e,
    (((h 0).1.add (h 1).1).add (h 2).1).cs_const hS, ((h 0).1.add (h 1).1).cs_add hS (h 2).1, (h 0).1.cs_add hS (h 1).1, hz, hz, hz,
    add_zero, add_zero, smul_zero]
  rfl

end Cells

end YMFlow.M3.Proofs.Ends
