module

public import YMFlow.M2.Proofs.PertStep.Change
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Laplace.Laplace04
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Laplace.Laplace07
import YMFlow.Lib.Misc.Misc29
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertstep, helper: Step 3 (`PartAmh`, `PartUnique`)

(e.change) at `(h, 2)` and the linearity of Maxwell coefficients give `a_h = π(G'_{h,2})` (`PartAmh`), since
`π(D²W'_0) = 1`, `π(D²W'_k) = 0` for `k ≥ 1` and `a^{(0)}_h = a_h`. For two orders the forms `G'` agree in the
common weights (l.graphs, `PartDep`), so the numbers agree (uniqueness of the Maxwell coefficient), the numbers
`a^{(k)}_i`, `i ≤ min(q,q')`, agree (x.jetform: polynomials in `a_1, …, a_i`; the truncated sequence), and the
forms `D^lW'_h(1) = G'_{h,l} - Σ_{i ≥ 1} a^{(h-i)}_i D^lW'_{h-i}(1)` agree by induction on `h`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- Part (iii) at a level with (ii) gives (e.change) with `K_m` and `G = D^lW_h(1)`. -/
theorem jet_of_reproduces {K : Construction N ε} (hO : Output.Stmt N ε K) (hJ : JetForm.Stmt N)
    (hGB : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N) {q m : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    {W : Fin (q + 1) → LocalAction N c Cj} {a : ℕ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}
    {W' : Fin (q + 1) → LocalAction N c' Cj'} (hL : PertLevel K q m W) (hR : Reproduces K q W a W')
    (H : HaarChart N) : IsJetChange K H q (Kseq K.params m) (actionForms W) a (actionForms W') :=
  (partChange hO hJ hGB hD q c Cj W (Kseq K.params m) hL.1 hL.2.2.2 (actionForms W)
    (fun _ _ _ _ => rfl) a c' Cj' W' H).1 hR

/-- (e.amh): `π(G'_{h,2}) = a_h`. -/
theorem maxwell_gprime {K : Construction N ε} (hJ : JetForm.Stmt N) {H : HaarChart N} {q m : ℕ}
    {Kq : Kern} {G : ℕ → (l : ℕ) → Form N l} {a : ℕ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}
    {W' : Fin (q + 1) → LocalAction N c' Cj'} (hL' : PertLevel K q (m + 1) W')
    (hjet : IsJetChange K H q Kq G a (actionForms W')) (h : ℕ) (h1 : 1 ≤ h) (hq : h ≤ q) :
    (M2.QuadForm.formKern (GprimeZ K H q Kq G h 2)).HasMaxwell (a h) := by
  rw [hjet h 2 le_rfl (by omega),
    Lib.Resolvent.formKern_sum (Finset.range (h + 1)) (fun i => coupCoeff q a (h - i) i)
      (fun i => actionForms W' (h - i) 2)]
  have := Lib.Laplace.hasMaxwell_sum (Finset.range (h + 1)) (fun i => coupCoeff q a (h - i) i)
    (fun i => M2.QuadForm.formKern (actionForms W' (h - i) 2)) (fun i => if h - i = 0 then 1 else 0)
    (fun i _ => Lib.Laplace.maxwell_actionForms hL' (h - i))
  refine Lib.Laplace.hasMaxwell_congr this ?_
  rw [Finset.sum_eq_single h]
  · rw [Nat.sub_self, if_pos rfl, mul_one, hJ.2.2.2.1 q a h h1 hq]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), mul_zero]
  · intro hn
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self h)) hn

/-- **(e.amh)** (`PartAmh`). -/
theorem partAmh {K : Construction N ε} (hO : Output.Stmt N ε K) (hJ : JetForm.Stmt N)
    (hGB : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N) :
    _root_.YMFlow.M2.PertStep.PartAmh N ε K := by
  intro q m _ c Cj W a c' Cj' W' hL hL' hR H h h1 hq
  exact maxwell_gprime hJ hL' (jet_of_reproduces hO hJ hGB hD hL hR H) h h1 hq

/-! ## Two orders -/

theorem exists_chart {K : Construction N ε} (hLap : Laplace.Stmt N ε K) : Nonempty (HaarChart N) := by
  obtain ⟨ε₀, -, -, hC, -⟩ := hLap 1 (fun _ => 0) 0
  obtain ⟨H, -⟩ := hC.1
  exact ⟨H⟩

theorem gprime_eq_qq' {K : Construction N ε} (hDep : GraphsBound.PartDep K) (H : HaarChart N)
    (Kq : Kern) {q q' : ℕ} {G G' : ℕ → (l : ℕ) → Form N l}
    (hGG : ∀ h l, 1 ≤ l → h ≤ min q q' → l + 2 * h ≤ 2 * min q q' + 3 → G h l = G' h l) {h l : ℕ}
    (hl : 2 ≤ l) (hw : l + 2 * h ≤ 2 * min q q' + 3) :
    GprimeZ K H q Kq G h l = GprimeZ K H q' Kq G' h l := by
  by_cases h0 : h = 0 ∧ l ≤ 2
  · simp only [GprimeZ, if_neg (show l ≠ 0 by omega), if_pos h0]
  · refine (hDep H Kq q q' G G' (l + 2 * h - 2) (by omega) ?_).1 h l (by omega) rfl
    intro h' l' hl' _ h2
    have hp : h' ≤ min q q' := by omega
    rw [if_pos (by omega), if_pos (by omega)]
    exact hGG h' l' (by omega) hp (by omega)

/-- The sequence `a` cut off above `i`. -/
def trunc (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ := fun n => if n ≤ i then a n else 0

theorem coupCoeff_trunc (hC : JetForm.PartCoup) {q : ℕ} (a b : ℕ → ℝ) (k i : ℕ) (hi : i ≤ q)
    (hab : ∀ n, 1 ≤ n → n ≤ i → a n = b n) : coupCoeff q a k i = coupCoeff q b k i := by
  obtain ⟨p, hp⟩ := hC.2.2 q k i hi
  rw [hp a, hp b]
  congr 2
  funext t
  have := t.isLt
  exact hab _ (by omega) (by omega)

theorem sum_trunc (b : ℕ → ℝ) (x : ℝ) {i q : ℕ} (hq : i ≤ q) (hb : ∀ n, i < n → b n = 0) :
    ∑ i' ∈ Finset.Icc 1 q, b i' * x ^ i' = ∑ i' ∈ Finset.Icc 1 i, b i' * x ^ i' :=
  (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hq) fun n hn hn' => by
    simp only [Finset.mem_Icc] at hn hn'
    rw [hb n (by omega), zero_mul]).symm

theorem coupCoeff_q (b : ℕ → ℝ) (k i q q' : ℕ) (hq : i ≤ q) (hq' : i ≤ q')
    (hb : ∀ n, i < n → b n = 0) : coupCoeff q b k i = coupCoeff q' b k i := by
  unfold coupCoeff
  congr 1
  funext x
  rw [sum_trunc b x hq hb, sum_trunc b x hq' hb]

/-- `a^{(k)}_i` depends only on `a_1, …, a_i` and not on `q ≥ i`. -/
theorem coupCoeff_eq (hC : JetForm.PartCoup) {q q' : ℕ} (a a' : ℕ → ℝ) (k i : ℕ) (hi : i ≤ q)
    (hi' : i ≤ q') (haa : ∀ n, 1 ≤ n → n ≤ i → a n = a' n) :
    coupCoeff q a k i = coupCoeff q' a' k i := by
  have hb : ∀ n, i < n → trunc a i n = 0 := fun n hn => by
    simp only [trunc]
    rw [if_neg (by omega)]
  calc coupCoeff q a k i = coupCoeff q (trunc a i) k i :=
        coupCoeff_trunc hC a _ k i hi fun n _ hn => by simp only [trunc, if_pos hn]
    _ = coupCoeff q' (trunc a i) k i := coupCoeff_q _ k i q q' hi hi' hb
    _ = coupCoeff q' a' k i :=
        (coupCoeff_trunc hC a' _ k i hi' fun n h1 hn => by
          simp only [trunc, if_pos hn]
          exact (haa n h1 hn).symm).symm

/-- (e.change) solved for `G'_{h,l}`. -/
theorem jet_split {K : Construction N ε} (hC : JetForm.PartCoup) {H : HaarChart N} {q : ℕ} {Kq : Kern}
    {G : ℕ → (l : ℕ) → Form N l} {a : ℕ → ℝ} {G' : ℕ → (l : ℕ) → Form N l}
    (hjet : IsJetChange K H q Kq G a G') {h l : ℕ} (hl : 2 ≤ l) (hw : l + 2 * h ≤ 2 * q + 3) :
    G' h l = GprimeZ K H q Kq G h l -
      ∑ i ∈ Finset.range h, coupCoeff q a (h - (i + 1)) (i + 1) • G' (h - (i + 1)) l := by
  rw [hjet h l hl hw, Finset.sum_range_succ', Nat.sub_zero, hC.1 q a h, one_smul]
  abel

theorem forms_eq {K : Construction N ε} (hC : JetForm.PartCoup) {H : HaarChart N} {q q' : ℕ}
    {Kq : Kern} {G GV : ℕ → (l : ℕ) → Form N l} {a a' : ℕ → ℝ} {F F' : ℕ → (l : ℕ) → Form N l}
    (hjW : IsJetChange K H q Kq G a F) (hjV : IsJetChange K H q' Kq GV a' F')
    (hG : ∀ h l, 2 ≤ l → l + 2 * h ≤ 2 * min q q' + 3 → GprimeZ K H q Kq G h l = GprimeZ K H q' Kq GV h l)
    (hcoup : ∀ k i, 1 ≤ i → i ≤ min q q' → coupCoeff q a k i = coupCoeff q' a' k i) :
    ∀ h l, 2 ≤ l → h ≤ min q q' → l + 2 * h ≤ 2 * min q q' + 3 → F h l = F' h l := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro l hl hp hw
    rw [jet_split hC hjW hl (by omega), jet_split hC hjV hl (by omega), hG h l hl hw]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hcoup _ _ (by omega) (by omega), ih (h - (i + 1)) (by omega) l hl (by omega) (by omega)]

/-- **Step 3** (`PartUnique`). -/
theorem partUnique {K : Construction N ε} (hLap : Laplace.Stmt N ε K) (hO : Output.Stmt N ε K)
    (hJ : JetForm.Stmt N) (hGB : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N) :
    _root_.YMFlow.M2.PertStep.PartUnique N ε K := by
  intro q q' m _ _ c₁ c₂ c₃ c₄ C₁ C₂ C₃ C₄ W V W' V' a a' hW hV hWV hW' hV' hRW hRV
  obtain ⟨H⟩ := exists_chart hLap
  have hjW := jet_of_reproduces hO hJ hGB hD hW hRW H
  have hjV := jet_of_reproduces hO hJ hGB hD hV hRV H
  have hG : ∀ h l, 2 ≤ l → l + 2 * h ≤ 2 * min q q' + 3 →
      GprimeZ K H q (Kseq K.params m) (actionForms W) h l =
        GprimeZ K H q' (Kseq K.params m) (actionForms V) h l :=
    fun h l hl hw => gprime_eq_qq' hGB.1 H _ hWV hl hw
  have ha : ∀ h, 1 ≤ h → h ≤ min q q' → a h = a' h := by
    intro h h1 hp
    have e1 := maxwell_gprime hJ hW' hjW h h1 (by omega)
    have e2 := maxwell_gprime hJ hV' hjV h h1 (by omega)
    rw [hG h 2 le_rfl (by omega)] at e1
    exact Lib.Laplace.hasMaxwell_unique e1 e2
  refine ⟨ha, fun h l hl hp hw => ?_⟩
  by_cases l1 : l = 1
  · subst l1
    rw [Lib.Misc.actionForms_one hD, Lib.Misc.actionForms_one hD]
  · exact forms_eq hJ.2.2 hjW hjV hG
      (fun k i h1 hi => coupCoeff_eq hJ.2.2 a a' k i (by omega) (by omega)
        fun n hn1 hn => ha n hn1 (by omega)) h l (by omega) hp hw

end YMFlow.M2.Proofs.PertStep
