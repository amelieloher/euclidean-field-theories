module

public import YMFlow.M3.Proofs.Reduction.Cx

/-!
# l.reduction, helper: invariance of the colour-summed densities of the exchanged graphs

`inv_dumb`: one vertex with four labels and two lines; `inv_theta`: two vertices with three labels joined by three
lines. Under the translation of all sites by `u` the colour sums do not change (`tw_pair`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {A B C D A' B' C' : Type} (X : Lie N) (u : Pt ℤ)

theorem tw3_prod (y z w : Dir → ℝ) (F G H : LieIdx N → Lib.Ward.T3) (r r' r'' : LieIdx N) :
    Lib.Ward.tw X u y F r * Lib.Ward.tw X u z G r' * Lib.Ward.tw X u w H r'' =
      Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => Lib.Ward.tw X u w (fun c => F a * G b * H c) r'') r') r := by
  simp only [tw_mul, tw_mul']

theorem sum_swap22 {I : Type} [Fintype I] (f : I → I → I → I → Lib.Ward.T3) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have := Finset.sum_comm (s := (Finset.univ : Finset (I × I))) (t := (Finset.univ : Finset _))
    (f := fun (p q : I × I) => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

theorem sum_swap33 {I : Type} [Fintype I] (f : I → I → I → I → I → I → Lib.Ward.T3) :
    ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', f a b c a' b' c' = ∑ a', ∑ b', ∑ c', ∑ a, ∑ b, ∑ c, f a b c a' b' c' := by
  have := Finset.sum_comm (s := (Finset.univ : Finset (I × I × I))) (t := (Finset.univ : Finset _))
    (f := fun (p q : I × I × I) => f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
  simpa only [Fintype.sum_prod_type] using this

variable {dA : SiteData A} {dB : SiteData B} {dC : SiteData C} {dD : SiteData D} {dA' : SiteData A'}
  {dB' : SiteData B'} {dC' : SiteData C'}

/-- **The dumbbell: a vertex with four labels and two lines.** -/
theorem inv_dumb {V : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → Lib.Ward.T3}
    {P : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} {Q : C × LieIdx N → D × LieIdx N → Lib.Ward.T3} (hV : Lib.Ward.C4 X dA dB dC dD V)
    (hP : Lib.Ward.C2 X dA dB P) (hQ : Lib.Ward.C2 X dC dD Q) (s1 : A) (s2 : B) (s3 : C) (s4 : D) :
    ∑ a, ∑ b, ∑ c, ∑ d, V (dA.shift u s1, a) (dB.shift u s2, b) (dC.shift u s3, c) (dD.shift u s4, d) *
        P (dA.shift u s1, a) (dB.shift u s2, b) * Q (dC.shift u s3, c) (dD.shift u s4, d) =
      ∑ a, ∑ b, ∑ c, ∑ d, V (s1, a) (s2, b) (s3, c) (s4, d) * P (s1, a) (s2, b) * Q (s3, c) (s4, d) := by
  -- the order of the sums
  have ro : ∀ (V' : LieIdx N → LieIdx N → LieIdx N → LieIdx N → Lib.Ward.T3) (P' Q' : LieIdx N → LieIdx N → Lib.Ward.T3),
      ∑ a, ∑ b, ∑ c, ∑ d, V' a b c d * P' a b * Q' c d = ∑ c, ∑ d, (∑ a, ∑ b, V' a b c d * P' a b) * Q' c d :=
    fun V' P' Q' => by
      rw [sum_swap22]
      simp only [Finset.sum_mul]
  rw [ro, ro]
  have inner : ∀ c d, ∑ a, ∑ b, V (dA.shift u s1, a) (dB.shift u s2, b) (dC.shift u s3, c) (dD.shift u s4, d) *
      P (dA.shift u s1, a) (dB.shift u s2, b) = Lib.Ward.tw X u (dC.pos s3) (fun c' => Lib.Ward.tw X u (dD.pos s4) (fun d' =>
        ∑ a, ∑ b, V (s1, a) (s2, b) (s3, c') (s4, d') * P (s1, a) (s2, b)) d) c := fun c d => by
    simp only [hV u, hP u]
    rw [tw_pair2]
    simp only [tw_sum, tw_mul]
  simp only [inner, hQ u]
  exact tw_pair2 X u _ _ _ _

/-- **The theta graph: two vertices with three labels and three lines.** -/
theorem inv_theta {v1 : A × LieIdx N → B × LieIdx N → C × LieIdx N → Lib.Ward.T3}
    {v2 : A' × LieIdx N → B' × LieIdx N → C' × LieIdx N → Lib.Ward.T3} {L1 : A × LieIdx N → A' × LieIdx N → Lib.Ward.T3}
    {L2 : B × LieIdx N → B' × LieIdx N → Lib.Ward.T3} {L3 : C × LieIdx N → C' × LieIdx N → Lib.Ward.T3}
    (h1 : Lib.Ward.C3 X dA dB dC v1) (h2 : Lib.Ward.C3 X dA' dB' dC' v2) (k1 : Lib.Ward.C2 X dA dA' L1) (k2 : Lib.Ward.C2 X dB dB' L2)
    (k3 : Lib.Ward.C2 X dC dC' L3) (s1 : A) (s2 : B) (s3 : C) (t1 : A') (t2 : B') (t3 : C') :
    ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', v1 (dA.shift u s1, a) (dB.shift u s2, b) (dC.shift u s3, c) *
        v2 (dA'.shift u t1, a') (dB'.shift u t2, b') (dC'.shift u t3, c') *
        L1 (dA.shift u s1, a) (dA'.shift u t1, a') * L2 (dB.shift u s2, b) (dB'.shift u t2, b') *
        L3 (dC.shift u s3, c) (dC'.shift u t3, c') =
      ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', v1 (s1, a) (s2, b) (s3, c) * v2 (t1, a') (t2, b') (t3, c') *
        L1 (s1, a) (t1, a') * L2 (s2, b) (t2, b') * L3 (s3, c) (t3, c') := by
  have ro : ∀ (w1 w2 : LieIdx N → LieIdx N → LieIdx N → Lib.Ward.T3) (M1 M2 M3 : LieIdx N → LieIdx N → Lib.Ward.T3),
      ∑ a, ∑ b, ∑ c, ∑ a', ∑ b', ∑ c', w1 a b c * w2 a' b' c' * M1 a a' * M2 b b' * M3 c c' =
        ∑ a', ∑ b', ∑ c', w2 a' b' c' * ∑ a, ∑ b, ∑ c, w1 a b c * (M1 a a' * M2 b b' * M3 c c') := fun w1 w2 M1 M2 M3 => by
    have e : ∀ a b c a' b' c', w1 a b c * w2 a' b' c' * M1 a a' * M2 b b' * M3 c c' =
        w2 a' b' c' * (w1 a b c * (M1 a a' * M2 b b' * M3 c c')) := fun _ _ _ _ _ _ => by ring
    simp only [e, Finset.mul_sum]
    exact sum_swap33 _
  rw [ro, ro]
  have inner : ∀ a' b' c', ∑ a, ∑ b, ∑ c, v1 (dA.shift u s1, a) (dB.shift u s2, b) (dC.shift u s3, c) *
      (L1 (dA.shift u s1, a) (dA'.shift u t1, a') * L2 (dB.shift u s2, b) (dB'.shift u t2, b') *
        L3 (dC.shift u s3, c) (dC'.shift u t3, c')) =
      Lib.Ward.tw X u (dA'.pos t1) (fun x' => Lib.Ward.tw X u (dB'.pos t2) (fun y' => Lib.Ward.tw X u (dC'.pos t3) (fun z' =>
        ∑ a, ∑ b, ∑ c, v1 (s1, a) (s2, b) (s3, c) * (L1 (s1, a) (t1, x') * L2 (s2, b) (t2, y') * L3 (s3, c) (t3, z'))) c')
          b') a' := fun a' b' c' => by
    simp only [h1 u, k1 u, k2 u, k3 u, tw3_prod X u]
    rw [tw_pair3]
    simp only [tw_sum, tw_mul']
  simp only [inner, h2 u]
  exact (tw_pair3 X u _ _ _ _ _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

/-- `inv_dumb` as one sum over the colours. -/
theorem inv_dumbP {V : A × LieIdx N → B × LieIdx N → C × LieIdx N → D × LieIdx N → Lib.Ward.T3}
    {P : A × LieIdx N → B × LieIdx N → Lib.Ward.T3} {Q : C × LieIdx N → D × LieIdx N → Lib.Ward.T3} (hV : Lib.Ward.C4 X dA dB dC dD V)
    (hP : Lib.Ward.C2 X dA dB P) (hQ : Lib.Ward.C2 X dC dD Q) (s1 : A) (s2 : B) (s3 : C) (s4 : D) :
    ∑ x : LieIdx N × LieIdx N × LieIdx N × LieIdx N, V (dA.shift u s1, x.1) (dB.shift u s2, x.2.1)
        (dC.shift u s3, x.2.2.1) (dD.shift u s4, x.2.2.2) * P (dA.shift u s1, x.1) (dB.shift u s2, x.2.1) *
        Q (dC.shift u s3, x.2.2.1) (dD.shift u s4, x.2.2.2) =
      ∑ x : LieIdx N × LieIdx N × LieIdx N × LieIdx N, V (s1, x.1) (s2, x.2.1) (s3, x.2.2.1) (s4, x.2.2.2) *
        P (s1, x.1) (s2, x.2.1) * Q (s3, x.2.2.1) (s4, x.2.2.2) := by
  simp only [Fintype.sum_prod_type]
  exact inv_dumb X u hV hP hQ s1 s2 s3 s4

/-- `inv_theta` as one sum over the colours. -/
theorem inv_thetaP {v1 : A × LieIdx N → B × LieIdx N → C × LieIdx N → Lib.Ward.T3}
    {v2 : A' × LieIdx N → B' × LieIdx N → C' × LieIdx N → Lib.Ward.T3} {L1 : A × LieIdx N → A' × LieIdx N → Lib.Ward.T3}
    {L2 : B × LieIdx N → B' × LieIdx N → Lib.Ward.T3} {L3 : C × LieIdx N → C' × LieIdx N → Lib.Ward.T3}
    (h1 : Lib.Ward.C3 X dA dB dC v1) (h2 : Lib.Ward.C3 X dA' dB' dC' v2) (k1 : Lib.Ward.C2 X dA dA' L1) (k2 : Lib.Ward.C2 X dB dB' L2)
    (k3 : Lib.Ward.C2 X dC dC' L3) (s1 : A) (s2 : B) (s3 : C) (t1 : A') (t2 : B') (t3 : C') :
    ∑ x : LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N,
        v1 (dA.shift u s1, x.1) (dB.shift u s2, x.2.1) (dC.shift u s3, x.2.2.1) *
        v2 (dA'.shift u t1, x.2.2.2.1) (dB'.shift u t2, x.2.2.2.2.1) (dC'.shift u t3, x.2.2.2.2.2) *
        L1 (dA.shift u s1, x.1) (dA'.shift u t1, x.2.2.2.1) * L2 (dB.shift u s2, x.2.1) (dB'.shift u t2, x.2.2.2.2.1) *
        L3 (dC.shift u s3, x.2.2.1) (dC'.shift u t3, x.2.2.2.2.2) =
      ∑ x : LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N × LieIdx N,
        v1 (s1, x.1) (s2, x.2.1) (s3, x.2.2.1) * v2 (t1, x.2.2.2.1) (t2, x.2.2.2.2.1) (t3, x.2.2.2.2.2) *
        L1 (s1, x.1) (t1, x.2.2.2.1) * L2 (s2, x.2.1) (t2, x.2.2.2.2.1) * L3 (s3, x.2.2.1) (t3, x.2.2.2.2.2) := by
  simp only [Fintype.sum_prod_type]
  exact inv_theta X u h1 h2 k1 k2 k3 s1 s2 s3 t1 t2 t3

end YMFlow.M3.Proofs.Reduction
