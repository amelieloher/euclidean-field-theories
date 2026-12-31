module

public import SigmaModel.Proofs.Cost.LiftOne.Geometry

/-! From the initial microscopic collar to every copy collar, L4802 and L4915. -/

@[expose] public section

namespace SigmaModel.CostLiftOne

variable {n L J k : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "G" => Site (t 0) (t 0)

/-- The fixed copy collar at any scale. -/
def copyInterior (a : G) (S i : ℕ) : Finset G :=
  square (a + (((10*L^i : ℕ) : ZMod (t 0)), ((10*L^i : ℕ) : ZMod (t 0))))
    (S-2*(10*L^i))

theorem support_all (D : ℕ → LiftStepData n L) (F : LiftLabel ((X).Grp k) n → Ξ → ℝ)
    (hk : k ≤ J) (hL : 0 < L) (hc : (X).IsCompatible g J)
    (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hker : ∀ i < k, ∀ (q : Ξ) a b, (X).liftHistoryStep D q i a b ≠ 0 →
      (X).liftParentDist (g i) i a.1 b.1 ≤ R i)
    (a : G) (S w : ℕ)
    (hroom : ∀ i ≤ k, (∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L+R l)) +
      10*(L : ℝ)^i ≤ w)
    (hF : ∀ α q, F α q ≠ 0 → ∀ x : G, owner (φ := φ) (L := L) k x = α.1 →
      x ∈ square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (S-2*w)) :
    (∀ α q, F α q ≠ 0 → ∀ x : G, owner (φ := φ) (L := L) k x = α.1 →
      x ∈ copyInterior (L := L) a S k) ∧
    (∀ i < k, ∀ α q, delta D g k F i α q ≠ 0 →
      ∀ x : G, owner (φ := φ) (L := L) i x = α.1 →
        x ∈ copyInterior (L := L) a S i) := by
  constructor
  · intro α q hα x hx
    have hm := hF α q hα x hx
    have hr := hroom k le_rfl
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hr
    have hz : (Periods.square (t 0) (t 0)).dist x x ≤ 0 :=
      (ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm])
    have hd : (Periods.square (t 0) (t 0)).dist x x + (10*L^k : ℕ) ≤ w := by
      push_cast
      linarith
    exact square_collar a x x hm hd
  · intro i hi α q hα x hx
    obtain ⟨c, y, hFc, hy, hdist⟩ := delta_support D hk hL hc F R hR hker hi q α x hx hα
    have hm := hF c q hFc y hy
    have hr := hroom i hi.le
    have hd : (Periods.square (t 0) (t 0)).dist y x + (10*L^i : ℕ) ≤ w := by
      rw [ObsEnergy.dist_symm]
      change ((X).per 0).dist x y + ((10*L^i : ℕ) : ℝ) ≤ w
      push_cast
      linarith
    exact square_collar a x y hm hd

end SigmaModel.CostLiftOne
