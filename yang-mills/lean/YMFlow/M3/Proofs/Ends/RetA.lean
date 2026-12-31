module

public import YMFlow.M3.Proofs.Ends.Func
public import YMFlow.M3.Proofs.Ends.End

/-!
# l.ends, helper: dressed vertices as sums over all labels at once

The effective vertices `F4r`, `W2r` at dressed slots are iterated sums. If the sum over all labels converges, the dressed vertex is that sum. Each lemma pulls
the inner sums out, one at a time.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

section Tools

variable {A B P Q : Type}

/-- An inner sum is pulled out of a factor. -/
theorem pull_sum {F : A × B → T3} {f : A → T3} {h : A → B → T3} (hs : Sm F) (hh : ∀ a, Sm (h a)) (e : ∀ a b, F (a, b) = f a * h a b) :
    (Sm fun a => f a * ∑' b, h a b) ∧ ∑' p, F p = ∑' a, f a * ∑' b, h a b := by
  have k : ∀ a, ∑' b, F (a, b) = f a * ∑' b, h a b := fun a => (tsum_congr (e a)).trans ((hh a).summable.tsum_mul_left _)
  refine ⟨?_, hs.tsum_prod.trans (tsum_congr k)⟩
  have := hs.iter
  simp only [k] at this
  exact this

/-- A family of products of coefficients is a family in `T3` on a larger index set. -/
theorem emb_sum {F : P → T3} (κ : Q → P) (hκ : Function.Injective κ) (h0 : ∀ p, F p ≠ 0 → ∃ q, κ q = p) {t : Q → Fin 3 → ℝ}
    (ht : ∀ q n, t q n = F (κ q) n) (hs : ∀ n, Summable fun q => |t q n|) : Sm F ∧ ∀ n, ∑' q, t q n = (∑' p, F p) n := by
  have h1 : Sm fun q => F (κ q) := Sm.of_abs fun n => (hs n).congr fun q => congrArg abs (ht q n)
  have h2 : Sm F := (hκ.summable_iff (f := fun p => n3 (F p)) fun p hp => by
    by_contra q
    exact hp (h0 p fun e => q (by rw [e, n3_zero]))).1 h1
  refine ⟨h2, fun n => (tsum_of_sm (n := n) h1 fun q => ht q n).trans (congrArg (fun y : T3 => y n) ?_)⟩
  exact hκ.tsum_eq fun p hp => h0 p hp

theorem sm_has {f : A → T3} (h : Sm f) {s : T3} (e : ∑' a, f a = s) : HasSum f s := e ▸ h.summable.hasSum

end Tools

variable {N : ℕ} {S : Type} {X : Lie N} {dS : SiteData S} {cp : S → Pt ℤ}
variable {V : (Fin 3 → S × LieIdx N) → T3} {V' : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3} {g : (Fin 2 → S × LieIdx N) → T3} {p : S × LieIdx N → T3}

/-! ## The inner sums converge -/

theorem P4_sm (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (x : Fin 2 ⊕ Fin 2 → S × LieIdx N) :
    Sm fun y : Fin 2 → S × LieIdx N => (V ![y 0, x (.inl 0), x (.inl 1)] * V ![y 1, x (.inr 0), x (.inr 1)]) * g y := by
  obtain ⟨h1, h2, -⟩ := P4_fold hV hg
  refine ((Vx.fold hS.ok hS.wt h1 hg.cv h2).1 x).congr fun y => congrArg n3 (congrArg (· * g y) (congrArg₂ (· * ·) (congrArg V ?_) (congrArg V ?_))) <;>
    funext r <;> fin_cases r <;> rfl

theorem U2_sm (hS : StOk N dS cp) (hV : Vx X dS V') (hg : Vx X dS g) (x : Fin 2 → S × LieIdx N) :
    Sm fun y : Fin 2 → S × LieIdx N => V' (Sum.elim x y) * g y := (Vx.fold hS.ok hS.wt hV.cv hg.cv (quad_fe hV hg)).1 x

theorem U4_sm (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (x : Fin 2 → S × LieIdx N) :
    Sm fun y : Fin 2 → S × LieIdx N => P4 V g (Sum.elim ![x 0, y 0] ![x 1, y 1]) * g y := by
  refine (U2_sm hS ((P4_vx hS hV hg).equiv eX) hg x).congr fun y => congrArg n3 (congrArg (· * g y) (congrArg _ ?_))
  funext r; rcases r with r | r <;> fin_cases r <;> rfl

theorem U6_sm (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) (x : Fin 2 → S × LieIdx N) :
    Sm fun y : Fin 2 → S × LieIdx N => (p (y 0) * V ![y 1, x 0, x 1]) * g y := by
  obtain ⟨h1, h2⟩ := U6_fold hV hg hp
  exact (Vx.fold (J := Fin 2) hS.ok hS.wt h1 hg.cv h2).1 x

theorem U6_lin (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) {p₁ p₂ p₃ : S × LieIdx N → T3} (h1 : Vx X dS fun x : Fin 1 → S × LieIdx N => p₁ (x 0))
    (h2 : Vx X dS fun x : Fin 1 → S × LieIdx N => p₂ (x 0)) (h3 : Vx X dS fun x : Fin 1 → S × LieIdx N => p₃ (x 0)) (x : Fin 2 → S × LieIdx N) :
    U6 V (fun i => p₁ i + (1 / 2 : ℝ) • p₂ i + (-1 : ℝ) • p₃ i) g x = U6 V p₁ g x + (1 / 2 : ℝ) • U6 V p₂ g x + (-1 : ℝ) • U6 V p₃ g x := by
  have s := (((U6_sm hS hV hg h1 x).summable.hasSum.add ((U6_sm hS hV hg h2 x).summable.hasSum.const_smul (1 / 2 : ℝ))).add
    ((U6_sm hS hV hg h3 x).summable.hasSum.const_smul (-1 : ℝ))).tsum_eq
  refine Eq.trans (tsum_congr fun y => ?_) s
  simp only [add_mul, smT]

/-! ## The dressed graphs as one sum -/

section One

variable {I : Type} [Fintype I] {f : (I → S × LieIdx N) → T3}

theorem one_P4 (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) {f : (Fin 2 ⊕ Fin 2 → S × LieIdx N) → T3}
    (hs : Sm fun q : (Fin 2 ⊕ Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) =>
      f q.1 * ((V ![q.2 0, q.1 (.inl 0), q.1 (.inl 1)] * V ![q.2 1, q.1 (.inr 0), q.1 (.inr 1)]) * g q.2)) :
    HasSum (fun z => f z * P4 V g z) (∑' q : (Fin 2 ⊕ Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N),
      f q.1 * ((V ![q.2 0, q.1 (.inl 0), q.1 (.inl 1)] * V ![q.2 1, q.1 (.inr 0), q.1 (.inr 1)]) * g q.2)) := by
  obtain ⟨h1, h2⟩ := pull_sum hs (P4_sm hS hV hg) fun _ _ => rfl
  exact sm_has h1 h2.symm

theorem one_U2 (hS : StOk N dS cp) (hV : Vx X dS V') (hg : Vx X dS g) {f : (Fin 2 → S × LieIdx N) → T3}
    (hs : Sm fun q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => f q.1 * (V' (Sum.elim q.1 q.2) * g q.2)) :
    HasSum (fun z => f z * U2 V' g z) (∑' q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N), f q.1 * (V' (Sum.elim q.1 q.2) * g q.2)) := by
  obtain ⟨h1, h2⟩ := pull_sum hs (U2_sm hS hV hg) fun _ _ => rfl
  exact sm_has h1 h2.symm

theorem one_U4 (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) {f : (Fin 2 → S × LieIdx N) → T3}
    (hs : Sm fun q : ((Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) × (Fin 2 → S × LieIdx N) =>
      (f q.1.1 * g q.1.2) * ((V ![q.2 0, q.1.1 0, q.1.2 0] * V ![q.2 1, q.1.1 1, q.1.2 1]) * g q.2)) :
    HasSum (fun z => f z * U4 V g z) (∑' q : ((Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) × (Fin 2 → S × LieIdx N),
      (f q.1.1 * g q.1.2) * ((V ![q.2 0, q.1.1 0, q.1.2 0] * V ![q.2 1, q.1.1 1, q.1.2 1]) * g q.2)) := by
  obtain ⟨h1, h2⟩ := pull_sum (f := fun a : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => f a.1 * g a.2)
    (h := fun (a : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) (y : Fin 2 → S × LieIdx N) =>
    (V ![y 0, a.1 0, a.2 0] * V ![y 1, a.1 1, a.2 1]) * g y) hs (fun a => P4_sm hS hV hg (Sum.elim ![a.1 0, a.2 0] ![a.1 1, a.2 1])) fun _ _ => rfl
  have e : ∀ a b : Fin 2 → S × LieIdx N, f a * g b * ∑' y : Fin 2 → S × LieIdx N, (V ![y 0, a 0, b 0] * V ![y 1, a 1, b 1]) * g y =
      f a * (P4 V g (Sum.elim ![a 0, b 0] ![a 1, b 1]) * g b) := fun a b => by
    rw [mul_assoc, mul_comm (g b)]; rfl
  obtain ⟨h3, h4⟩ := pull_sum h1 (U4_sm hS hV hg) e
  exact sm_has h3 (h4.symm.trans h2.symm)

theorem one_U6 (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => p (x 0)) {f : (Fin 2 → S × LieIdx N) → T3}
    (hs : Sm fun q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => f q.1 * ((p (q.2 0) * V ![q.2 1, q.1 0, q.1 1]) * g q.2)) :
    HasSum (fun z => f z * U6 V p g z) (∑' q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N),
      f q.1 * ((p (q.2 0) * V ![q.2 1, q.1 0, q.1 1]) * g q.2)) := by
  obtain ⟨h1, h2⟩ := pull_sum hs (U6_sm hS hV hg hp) fun _ _ => rfl
  exact sm_has h1 h2.symm

/-- The same for a tadpole which is itself a sum. -/
theorem one_U6' {B : Type} {h : S × LieIdx N → B → T3} (hS : StOk N dS cp) (hV : Vx X dS V) (hg : Vx X dS g) (hh : ∀ i, Sm (h i))
    (hp : Vx X dS fun x : Fin 1 → S × LieIdx N => ∑' b, h (x 0) b) {f : (Fin 2 → S × LieIdx N) → T3}
    (hs : Sm fun q : ((Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) × B => (f q.1.1 * (V ![q.1.2 1, q.1.1 0, q.1.1 1] * g q.1.2)) * h (q.1.2 0) q.2) :
    HasSum (fun z => f z * U6 V (fun i => ∑' b, h i b) g z) (∑' q : ((Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) × B,
      (f q.1.1 * (V ![q.1.2 1, q.1.1 0, q.1.1 1] * g q.1.2)) * h (q.1.2 0) q.2) := by
  obtain ⟨h1, h2⟩ := pull_sum (f := fun a : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => f a.1 * (V ![a.2 1, a.1 0, a.1 1] * g a.2))
    (h := fun (a : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N)) (b : B) => h (a.2 0) b) hs (fun a => hh (a.2 0)) fun _ _ => rfl
  have e : ∀ a b : Fin 2 → S × LieIdx N, (f a * (V ![b 1, a 0, a 1] * g b)) * ∑' k, h (b 0) k = f a * (((∑' k, h (b 0) k) * V ![b 1, a 0, a 1]) * g b) :=
    fun a b => by ring
  have h3 : Sm fun q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => f q.1 * (((∑' k, h (q.2 0) k) * V ![q.2 1, q.1 0, q.1 1]) * g q.2) :=
    h1.congr fun q => congrArg n3 (e q.1 q.2)
  have h4 := one_U6 (p := fun i => ∑' b, h i b) hS hV hg hp h3
  rwa [← tsum_congr fun q : (Fin 2 → S × LieIdx N) × (Fin 2 → S × LieIdx N) => e q.1 q.2, ← h2] at h4

end One

end YMFlow.M3.Proofs.Ends
