module

public import YMFlow.M3.Proofs.Compare.Link
public import YMFlow.M3.Proofs.Compare.TV
public import YMFlow.M3.Proofs.Compare.Mat

/-!
# l.compare: a line composed with two kernels as a vertex with free slots

The first line of a graph with two vertices is `κ(e,z) = Σ_{x,y} θ(e,x,y,z) J₁(e,x) J₂(x,y) m(y,z)`, with a weight `θ` of
the sites. The kernels `J₁`, `J₂` are joined to the first vertex, which has then seven slots
`(s₁, y, s₂; e, e', x, x')` (`W7`), the weight contains `1(e = e')1(x = x')` (`dl`), and the lines are `L₁`, `m`, `L₂`: the graph is a
sum of l.twovertices with `k₁ = 4` (`ext7`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The order of the slots of `W7`. -/
@[expose] def sg7 : Equiv.Perm (Fin 7) := ⟨![3, 0, 2, 4, 5, 6, 1], ![1, 6, 2, 0, 3, 4, 5], by decide, by decide⟩

/-- The vertex `V(e,s₁,s₂)J₁(e',x)J₂(x',y)` with `e`, `e'` and `x`, `x'` at the same sites. -/
@[expose] def W7 (V : (Fin 3 → JSlot N) → T3) (J₁ J₂ : (Fin 2 → JSlot N) → T3) (c : Fin (4 + 3) → JSlot N) : T3 :=
  lnk (l := 7) (finSumFinEquiv (m := 5) (n := 2)) 4 0 (lnk (l := 5) (finSumFinEquiv (m := 3) (n := 2)) 0 0 V J₁) J₂ fun r => c (sg7 r)

theorem vok_W7 (hb : 0 < b) {X : Lie N} {V : (Fin 3 → JSlot N) → T3} {J₁ J₂ : (Fin 2 → JSlot N) → T3}
    (hV : VOk X (jointSiteSites b) fun _ : Unit => V) (h₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (h₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂) : VOk X (jointSiteSites b) fun _ : Unit => W7 V J₁ J₂ :=
  (vok_link (sok_jointSite hb) (finCell_jointSite hb) (m := 4) (n := 1) (l := 7)
    (vok_link (sok_jointSite hb) (finCell_jointSite hb) (m := 2) (n := 1) (l := 5) hV h₁ finSumFinEquiv 0 0) h₂ finSumFinEquiv 4 0).perm sg7

open Classical in
theorem W7_val (V : (Fin 3 → JSlot N) → T3) (J₁ J₂ : (Fin 2 → JSlot N) → T3) (c : Fin (4 + 3) → JSlot N) :
    W7 V J₁ J₂ c = if (c 5).1 = (c 6).1 then (if (c 3).1 = (c 4).1 then V ![c 3, c 0, c 2] * J₁ ![c 4, c 5] else 0) * J₂ ![c 6, c 1]
      else 0 := by
  have e1 : (fun r : Fin 3 => c (sg7 (finSumFinEquiv (m := 5) (n := 2) (.inl (finSumFinEquiv (m := 3) (n := 2) (.inl r)))))) =
      ![c 3, c 0, c 2] := funext fun r => by fin_cases r <;> rfl
  have e2 : (fun r : Fin 2 => c (sg7 (finSumFinEquiv (m := 5) (n := 2) (.inl (finSumFinEquiv (m := 3) (n := 2) (.inr r)))))) =
      ![c 4, c 5] := funext fun r => by fin_cases r <;> rfl
  have e3 : (fun r : Fin 2 => c (sg7 (finSumFinEquiv (m := 5) (n := 2) (.inr r)))) = ![c 6, c 1] :=
    funext fun r => by fin_cases r <;> rfl
  rw [← e1, ← e2, ← e3]
  unfold W7 lnk
  by_cases h : (c 5).1 = (c 6).1
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    refine congrArg₂ (· * ·) ?_ rfl
    by_cases h' : (c 3).1 = (c 4).1
    · exact (if_pos h').trans (if_pos h').symm
    · exact (if_neg h').trans (if_neg h').symm
  · exact (if_neg h).trans (if_neg h).symm

open Classical in
/-- The weight which joins the colours of the doubled slots. -/
@[expose] def dl (c : Fin (4 + 3) → JSlot N) : ℝ := if c 3 = c 4 ∧ c 5 = c 6 then 1 else 0

theorem dl_abs (c : Fin (4 + 3) → JSlot N) : |dl c| ≤ 1 := by
  unfold dl; split_ifs <;> simp

/-- The vertex `V'` with the slots `0`, `1` exchanged. -/
@[expose] def sw (V' : (Fin 3 → JSlot N) → T3) (d : Fin (0 + 3) → JSlot N) : T3 := V' ![d 1, d 0, d 2]

theorem vok_sw {X : Lie N} {V' : (Fin 3 → JSlot N) → T3} (h : VOk X (jointSiteSites b) fun _ : Unit => V') :
    VOk X (jointSiteSites b) fun _ : Unit => sw V' := by
  have e : (fun _ : Unit => sw V') = fun _ c => V' fun r => c (Equiv.swap (0 : Fin 3) 1 r) := funext fun _ => funext fun c =>
    congrArg V' (funext fun r => by fin_cases r <;> rfl)
  rw [e]; exact h.perm (Equiv.swap 0 1)

/-- The summand of l.twovertices with vertices in the ring of the power series. -/
@[expose] def Fg (b : ℕ) {k₁ k₂ : ℕ} (V : (Fin (k₁ + 3) → JSlot N) → T3) (V' : (Fin (k₂ + 3) → JSlot N) → T3)
    (w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (L₀ L₁ L₂ : TKer N JSite JSite)
    (p : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N)) : T3 :=
  if sCellPt b (p.1 0).1 = 0 then
    w p.1 p.2 • (V p.1 * V' p.2 * (lin L₀ ![p.1 0, p.2 0] * lin L₁ ![p.1 1, p.2 1] * lin L₂ ![p.1 2, p.2 2])) else 0

theorem tvs_at {k₁ k₂ : ℕ} (V : (Fin (k₁ + 3) → JSlot N) → T3) (V' : (Fin (k₂ + 3) → JSlot N) → T3)
    (w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (L₀ L₁ L₂ : TKer N JSite JSite) (n : Fin 3)
    (p : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N)) :
    twoVertexSummand b (fun c j => V c j) (fun c j => V' c j) ![L₀, L₁, L₂] w n p = Fg b V V' w L₀ L₁ L₂ p n := by
  unfold twoVertexSummand Fg
  by_cases h : sCellPt b (p.1 0).1 = 0
  · rw [if_pos h, if_pos h, T3.coefProd_eq_prod, Fin.prod_univ_five]
    show w _ _ * _ = w _ _ * _
    congr 1
    show (V p.1 * V' p.2 * lin L₀ ![p.1 0, p.2 0] * lin L₁ ![p.1 1, p.2 1] * lin L₂ ![p.1 2, p.2 2]) n = _
    rw [mul_assoc (V p.1 * V' p.2), mul_assoc (V p.1 * V' p.2)]
  · rw [if_neg h, if_neg h]; rfl

theorem sm_Fg {k₁ k₂ : ℕ} {V : (Fin (k₁ + 3) → JSlot N) → T3} {V' : (Fin (k₂ + 3) → JSlot N) → T3}
    {w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {L₀ L₁ L₂ : TKer N JSite JSite}
    (h : ∀ n, Summable fun p => |twoVertexSummand b (fun c j => V c j) (fun c j => V' c j) ![L₀, L₁, L₂] w n p|) :
    Sm (Fg b V V' w L₀ L₁ L₂) := by
  have h' : ∀ n, Summable fun p => |Fg b V V' w L₀ L₁ L₂ p n| := fun n => (h n).congr fun p => by rw [tvs_at]
  exact ((h' 0).add (h' 1)).add (h' 2)

theorem tvs_sum {k₁ k₂ : ℕ} {V : (Fin (k₁ + 3) → JSlot N) → T3} {V' : (Fin (k₂ + 3) → JSlot N) → T3}
    {w : (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {L₀ L₁ L₂ : TKer N JSite JSite}
    (h : Sm (Fg b V V' w L₀ L₁ L₂)) (n : Fin 3) :
    twoVertexSum b (fun c j => V c j) (fun c j => V' c j) ![L₀, L₁, L₂] w n = (∑' p, Fg b V V' w L₀ L₁ L₂ p) n := by
  rw [T3.tsum_apply h.summable]
  exact tsum_congr fun p => tvs_at V V' w L₀ L₁ L₂ n p

/-- Fubini's theorem. -/
theorem sm_fub {A B : Type} {f : A × B → T3} (h : Sm f) : (Sm fun a => ∑' b, f (a, b)) ∧ ∑' a, ∑' b, f (a, b) = ∑' p, f p := by
  have h1 : Summable fun p => n3 (f p) := h
  have hf : ∀ a, Sm fun b => f (a, b) := fun a => h1.prod_factor a
  refine ⟨Summable.of_nonneg_of_le (fun _ => n3_nonneg _) (fun a => n3_tsum_le (hf a)) h1.prod, ?_⟩
  exact (h.summable.tsum_prod' fun a => (hf a).summable).symm

/-! ## The line composed with two kernels -/

/-- The kernel of the composed line. -/
@[expose] def kap (th : JSite → JSite → JSite → JSite → ℝ) (J₁ J₂ : (Fin 2 → JSlot N) → T3) (m : TKer N JSite JSite) (e z : JSlot N) : T3 :=
  ∑' q : JSlot N × JSlot N, th e.1 q.1.1 q.2.1 z.1 • (J₁ ![e, q.1] * J₂ ![q.1, q.2] * lin m ![q.2, z])

/-- The graph with two vertices and a function `k` as the first line; the cell is at the second slot. -/
@[expose] def T2 (V V' : (Fin 3 → JSlot N) → T3) (k : JSlot N → JSlot N → T3) (L₁ L₂ : TKer N JSite JSite) : (I6 → JSlot N) → T3 :=
  fun s => V22 V V' s * (k (s (.inl 0)) (s (.inr 0)) * lin L₁ ![s (.inl 1), s (.inr 1)] * lin L₂ ![s (.inl 2), s (.inr 2)])

/-- The weight of l.twovertices. -/
@[expose] def w7 (th : JSite → JSite → JSite → JSite → ℝ) (c : Fin (4 + 3) → JSlot N) (d : Fin (0 + 3) → JSlot N) : ℝ :=
  dl c * th (c 3).1 (c 5).1 (c 1).1 (d 1).1

private def E7 (p : (I6 → JSlot N) × (JSlot N × JSlot N)) : (Fin (4 + 3) → JSlot N) × (Fin (0 + 3) → JSlot N) :=
  (![p.1 (.inl 1), p.2.2, p.1 (.inl 2), p.1 (.inl 0), p.1 (.inl 0), p.2.1, p.2.1], ![p.1 (.inr 1), p.1 (.inr 0), p.1 (.inr 2)])

private theorem E7_inj : Function.Injective (E7 (N := N)) := fun p p' h => by
  have h1 : ∀ r, (E7 p).1 r = (E7 p').1 r := fun r => by rw [h]
  have h2 : ∀ r, (E7 p).2 r = (E7 p').2 r := fun r => by rw [h]
  refine Prod.ext (funext fun r => ?_) (Prod.ext (h1 5) (h1 1))
  rcases r with r | r <;> fin_cases r
  · exact h1 3
  · exact h1 0
  · exact h1 2
  · exact h2 1
  · exact h2 0
  · exact h2 2

section Main

variable {V V' : (Fin 3 → JSlot N) → T3} {J₁ J₂ : (Fin 2 → JSlot N) → T3} {th : JSite → JSite → JSite → JSite → ℝ}
  {L₁ m L₂ : TKer N JSite JSite}

private theorem E7_range (p : (Fin (4 + 3) → JSlot N) × (Fin (0 + 3) → JSlot N)) (h : Fg b (W7 V J₁ J₂) (sw V') (w7 th) L₁ m L₂ p ≠ 0) :
    p ∈ Set.range (E7 (N := N)) := by
  have hd : dl p.1 ≠ 0 := fun h0 => h (by unfold Fg w7; split_ifs <;> simp [h0])
  have hd' : p.1 3 = p.1 4 ∧ p.1 5 = p.1 6 := by by_contra q; exact hd (by unfold dl; rw [if_neg q])
  refine ⟨(Sum.elim ![p.1 3, p.1 0, p.1 2] ![p.2 1, p.2 0, p.2 2], (p.1 5, p.1 1)), Prod.ext (funext fun r => ?_) (funext fun r => ?_)⟩
  · fin_cases r
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hd'.1
    · rfl
    · exact hd'.2
  · fin_cases r <;> rfl

private theorem E7_at (s : I6 → JSlot N) (q : JSlot N × JSlot N) : Fg b (W7 V J₁ J₂) (sw V') (w7 th) L₁ m L₂ (E7 (s, q)) =
    if sCellPt b (s (.inl 1)).1 = 0 then V22 V V' s * (lin L₁ ![s (.inl 1), s (.inr 1)] * lin L₂ ![s (.inl 2), s (.inr 2)]) *
      th (s (.inl 0)).1 q.1.1 q.2.1 (s (.inr 0)).1 • (J₁ ![s (.inl 0), q.1] * J₂ ![q.1, q.2] * lin m ![q.2, s (.inr 0)]) else 0 := by
  unfold Fg
  refine if_congr Iff.rfl ?_ rfl
  have e1 : W7 V J₁ J₂ (E7 (s, q)).1 = V (fun r => s (.inl r)) * J₁ ![s (.inl 0), q.1] * J₂ ![q.1, q.2] := by
    rw [W7_val]
    refine (if_pos rfl).trans (congrArg₂ (· * ·) ((if_pos rfl).trans (congrArg₂ (· * ·) (congrArg V ?_) rfl)) rfl)
    exact funext fun r => by fin_cases r <;> rfl
  have e2 : sw V' (E7 (s, q)).2 = V' fun r => s (.inr r) := congrArg V' (funext fun r => by fin_cases r <;> rfl)
  have e3 : w7 th (E7 (s, q)).1 (E7 (s, q)).2 = th (s (.inl 0)).1 q.1.1 q.2.1 (s (.inr 0)).1 := by
    unfold w7 dl
    rw [if_pos ⟨rfl, rfl⟩, one_mul]; rfl
  rw [e1, e2, e3, smul_T3, smul_T3]
  show hT _ * (V _ * J₁ _ * J₂ _ * V' _ * (lin L₁ ![s (.inl 1), s (.inr 1)] * lin m ![q.2, s (.inr 0)] * lin L₂ ![s (.inl 2), s (.inr 2)])) = _
  unfold V22
  ring

/-- **The graph with the composed line is a sum of l.twovertices.** -/
theorem ext7 (hF : Sm (Fg b (W7 V J₁ J₂) (sw V') (w7 th) L₁ m L₂))
    (hk : ∀ e z : JSlot N, Sm fun q : JSlot N × JSlot N => th e.1 q.1.1 q.2.1 z.1 • (J₁ ![e, q.1] * J₂ ![q.1, q.2] * lin m ![q.2, z])) :
    SmC b (.inl 1) w1 (T2 V V' (kap th J₁ J₂ m) L₁ L₂) ∧
      CG b (.inl 1) w1 (T2 V V' (kap th J₁ J₂ m) L₁ L₂) = ∑' p, Fg b (W7 V J₁ J₂) (sw V') (w7 th) L₁ m L₂ p := by
  have h1 := sm_fub (hF.comp_inj E7_inj)
  have e : ∀ s : I6 → JSlot N, ∑' q, Fg b (W7 V J₁ J₂) (sw V') (w7 th) L₁ m L₂ (E7 (s, q)) =
      if sCellPt b (s (.inl 1)).1 = 0 then w1 (fun r => (s r).1) • T2 V V' (kap th J₁ J₂ m) L₁ L₂ s else 0 := fun s => by
    simp only [E7_at]
    split_ifs
    · rw [(hk _ _).summable.tsum_mul_left]
      show _ = (1 : ℝ) • _
      rw [one_smul]
      unfold T2 kap
      ring
    · exact tsum_zero
  refine ⟨Eq.mp (congrArg Sm (funext e)) h1.1, ?_⟩
  unfold CG
  rw [← funext e, h1.2]
  exact E7_inj.tsum_eq fun p hp => E7_range p hp

end Main

end YMFlow.M3.Proofs.Compare
