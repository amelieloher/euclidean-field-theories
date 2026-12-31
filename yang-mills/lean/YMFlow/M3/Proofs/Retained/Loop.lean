module

public import YMFlow.M3.Proofs.Retained.Vtx4
public import YMFlow.M3.Proofs.Retained.Blk
public import YMFlow.M3.Proofs.Retained.Dual

/-!
# x.retained, stage C5: the blocks of the contracted vertices

The labels `Ff ⊕ {ψ // int ψ}`, the blocks of `𝒦`, `𝒟`, of the contracted vertices and of a pair, and their relations in the ring `LK`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

/-- A sum over all labels which is carried by the image of `g`. -/
theorem res_sum {α β : Type} {g : β → α} (hg : Function.Injective g) {u : α → T3} (hu : ∀ k, (∀ y, g y ≠ k) → u k = 0) :
    ∑' y, u (g y) = ∑' k, u k :=
  hg.tsum_eq fun k hk => by
    by_contra hn
    exact hk (hu k fun y e => hn ⟨y, e⟩)

theorem DD.res {α β α' β' : Type} {w : α → ℝ} {v : β → ℝ} {A : α → β → T3} (h : DD w v A) (i : α' → α) (j : β' → β) :
    DD (fun a => w (i a)) (fun b => v (j b)) fun a b => A (i a) (j b) := fun K => by
  obtain ⟨C, hC, h1⟩ := h K; exact ⟨C, hC, fun a b => h1 _ _⟩

theorem LL.res {α β α' β' : Type} {w : α → ℝ} {v : β → ℝ} {A : α → β → T3} (h : LL w v A) (i : α' → α) (j : β' → β) :
    LL (fun a => w (i a)) (fun b => v (j b)) fun a b => A (i a) (j b) :=
  ⟨fun K => by obtain ⟨m, C, hC, h1⟩ := h.1 K; exact ⟨m, C, hC, fun a b => h1 _ _⟩,
    fun K => by obtain ⟨m, C, hC, h1⟩ := h.2 K; exact ⟨m, C, hC, fun a b => h1 _ _⟩⟩

variable {F Gp Ff : Type}

/-- The restriction to the fine labels. -/
def rF (f : Ff → F) (A : F → F → T3) : Ff → Ff → T3 := fun a b => A (f a) (f b)

/-- The restriction to fine labels and internal gauge labels. -/
def rH (f : Ff → F) (int : Gp → Prop) (A : F → Gp → T3) : Ff → {ψ // int ψ} → T3 := fun a ψ => A (f a) ψ.1

/-- The restriction to internal gauge labels. -/
def rG (int : Gp → Prop) (A : Gp → Gp → T3) : {ψ // int ψ} → {ψ // int ψ} → T3 := fun a b => A a.1 b.1

/-- The weight on `Ff ⊕ internal`. -/
def wO (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) : Ff ⊕ {ψ // int ψ} → ℝ := Sum.elim (fun a => v.wF (f a)) fun ψ => v.wG ψ.1

open Classical in
/-- The identity matrix. -/
def J1 {α : Type} : α → α → T3 := I3

theorem J1_eq {α : Type} [DecidableEq α] : (J1 : α → α → T3) = I3 := by
  funext a b
  unfold J1 I3
  by_cases e : a = b
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e]

theorem J1_symm {α : Type} (a b : α) : (J1 a b : T3) = J1 b a := by
  unfold J1 I3
  by_cases e : a = b
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg fun q => e q.symm]

theorem J1_ll {α : Type} {w : α → ℝ} (hw : IsWt w) : LL w w (J1 : α → α → T3) := LK.ll_one hw

theorem J1_mm {α β : Type} (A : α → β → T3) : mm J1 A = A := by classical exact mm_one_left A

theorem mm_J1 {α β : Type} (A : α → β → T3) : mm A J1 = A := by classical exact mm_one_right A

/-- A pair `(G, M)` of `(𝒦, 𝒟)` on the fine labels and the internal functions. -/
structure LP (v : VD F Gp) (f : Ff → F) (int : Gp → Prop) (G : Ff → Ff → T3) (M : {ψ // int ψ} → Ff → T3) : Prop where
  G_ll : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) G
  M_ll : LL (fun ψ : {ψ // int ψ} => v.wG ψ.1) (fun a => v.wF (f a)) M
  G_symm : ∀ a b, G a b = G b a
  GK : ∀ a b, mm G (rF f v.K) a b + mm (rH f int v.D) M a b = J1 a b
  MD : mm M (rH f int v.D) = J1

namespace Loc

variable {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} (h : Loc v f int)

include h

theorem wt : LK.Wt (wO v f int) := LK.wt_mk (wt_sum (Lib.Ward.IsWt.comp h.ok.hF h.inj) (Lib.Ward.IsWt.comp h.ok.hG Subtype.val_injective))

/-! ## Products of restrictions -/

theorem rF_rF {A B : F → F → T3} (hz : ∀ a k b, (∀ y, f y ≠ k) → A (f a) k * B k (f b) = 0) : mm (rF f A) (rF f B) = rF f (mm A B) := by
  funext a b; exact res_sum h.inj (u := fun k => A (f a) k * B k (f b)) fun k hk => hz a k b hk

theorem rF_rH (A : F → F → T3) {B : F → Gp → T3} (hB : ∀ ψ k, k ∉ v.supp ψ → B k ψ = 0) :
    mm (rF f A) (rH f int B) = rH f int (mm A B) := by
  funext a ψ
  refine res_sum h.inj (u := fun k => A (f a) k * B k ψ.1) fun k hk => ?_
  rw [hB ψ.1 k fun q => ?_, mul_zero]
  obtain ⟨g, e⟩ := h.fine ψ.1 ψ.2 k q
  exact hk g e

omit h in
theorem rH_rG (A : F → Gp → T3) {C : Gp → Gp → T3} (hC : ∀ ω ψ, ¬ int ω → C ω ψ = 0) : mm (rH f int A) (rG int C) = rH f int (mm A C) := by
  funext a ψ
  refine res_sum Subtype.val_injective (u := fun ω => A (f a) ω * C ω ψ.1) fun ω hω => ?_
  rw [hC ω ψ.1 fun q => hω ⟨ω, q⟩ rfl, mul_zero]

theorem E_supp (x : F → T3) (ψ : Gp) (k : F) (hk : k ∉ v.supp ψ) : Ex v x k ψ = 0 :=
  (tsum_congr fun i => (congrArg (x i * ·) (h.ok.D1_supp ψ i k hk)).trans (mul_zero _)).trans tsum_zero

theorem E2_supp (x y : F → T3) (ψ : Gp) (k : F) (hk : k ∉ v.supp ψ) : E2x v x y k ψ = 0 :=
  (tsum_congr fun i => (congrArg (ox x y i * ·) (h.ok.D2_supp ψ i.1 i.2 k hk)).trans (mul_zero _)).trans tsum_zero

theorem not_supp {ψ : Gp} (hψ : int ψ) {k : F} (hk : ∀ y, f y ≠ k) : k ∉ v.supp ψ := fun q => by
  obtain ⟨g, e⟩ := h.fine ψ hψ k q; exact hk g e

theorem Bf_fine {φ : Gp → T3} (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) {k : F} (hk : ∀ y, f y ≠ k) (b : F) : Bf v φ k b = 0 := by
  refine (tsum_congr fun ψ => ?_).trans tsum_zero
  by_cases hψ : int ψ
  · exact (congrArg (φ ψ * ·) (h.ok.D1_supp ψ b k (h.not_supp hψ hk))).trans (mul_zero _)
  · rw [hi ψ hψ, zero_mul]

theorem Bt_fine (x : F → T3) {φ : Gp → T3} (hi : ∀ ψ, ¬ int ψ → φ ψ = 0) {k : F} (hk : ∀ y, f y ≠ k) (b : F) : Bt v x φ k b = 0 := by
  refine (tsum_congr fun p => ?_).trans tsum_zero
  by_cases hψ : int p.2
  · exact (congrArg (ox x φ p * ·) (h.ok.D2_supp p.2 p.1 b k (h.not_supp hψ hk))).trans (mul_zero _)
  · unfold ox; rw [hi p.2 hψ, mul_zero, zero_mul]

/-! ## The relations on shell -/

/-- `S_x𝒟 = -𝒦𝒟_x`. -/
theorem SxD {x : F → T3} (hx : Vd v.wF x) (s : Shell v f x) :
    mm (rF f (Sx v x)) (rH f int v.D) = fun a ψ => -mm (rF f v.K) (rH f int (Ex v x)) a ψ := by
  rw [h.rF_rH _ h.ok.D_supp, h.rF_rH _ (h.E_supp x)]
  funext a ψ
  show mm (Sx v x) v.D (f a) ψ.1 = -mm v.K (Ex v x) (f a) ψ.1
  rw [h.ok.mm_supp _ v.D h.ok.D_supp, h.ok.mm_supp _ (Ex v x) (h.E_supp x), eq_neg_iff_add_eq_zero, ← h.one hx (f a) ψ.1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h.shell_supp s ψ.2 hk, zero_mul, add_zero]

/-- The second-order vector: `𝒦z + Φ'''(x,y,·) = 0` at the fine labels. -/
def Shell2 (v : VD F Gp) (f : Ff → F) (x y z : F → T3) : Prop := ∀ g, mv v.K z (f g) + mv (Sx v x) y (f g) = 0

/-- `(V_{xy} + S_z)𝒟 + S_x𝒟_y + S_y𝒟_x + 𝒦(𝒟_{xy} + 𝒟_z) = 0`. -/
theorem SxD2 {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) (s : Shell v f x) (s' : Shell v f y)
    (s2 : Shell2 v f x y z) (a : Ff) (ψ : {ψ // int ψ}) :
    mm (rF f fun a b => Vx v x y a b + Sx v z a b) (rH f int v.D) a ψ + mm (rF f (Sx v x)) (rH f int (Ex v y)) a ψ +
      mm (rF f (Sx v y)) (rH f int (Ex v x)) a ψ + mm (rF f v.K) (rH f int fun k φ => E2x v x y k φ + Ex v z k φ) a ψ = 0 := by
  rw [h.rF_rH _ h.ok.D_supp, h.rF_rH _ (h.E_supp y), h.rF_rH _ (h.E_supp x),
    h.rF_rH (B := fun k φ => E2x v x y k φ + Ex v z k φ) _ fun ψ k hk => by rw [h.E2_supp x y ψ k hk, h.E_supp z ψ k hk, add_zero]]
  show mm _ v.D (f a) ψ.1 + mm (Sx v x) (Ex v y) (f a) ψ.1 + mm (Sx v y) (Ex v x) (f a) ψ.1 + mm v.K _ (f a) ψ.1 = 0
  rw [h.ok.mm_supp _ v.D h.ok.D_supp, h.ok.mm_supp _ (Ex v y) (h.E_supp y), h.ok.mm_supp _ (Ex v x) (h.E_supp x),
    h.ok.mm_supp _ (fun k φ => E2x v x y k φ + Ex v z k φ) fun ψ k hk => by rw [h.E2_supp x y ψ k hk, h.E_supp z ψ k hk, add_zero]]
  have t1 := h.three hx hy s s' ψ.2 (f a)
  have t2 := h.one hz (f a) ψ.1
  have e := congrArg₂ (· + ·) t1 t2
  rw [add_zero, ← Finset.sum_add_distrib] at e
  rw [← e]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨g, rfl⟩ := h.fine ψ.1 ψ.2 k hk
  linear_combination (-(v.D1 (f a) (f g) ψ.1)) * s2 g

end Loc

end YMFlow.M3.Proofs.Retained
