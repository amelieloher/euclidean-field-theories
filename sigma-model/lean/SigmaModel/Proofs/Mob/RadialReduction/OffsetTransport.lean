module

public import SigmaModel.Proofs.Mob.RadialReduction.TransportOnPeriods
public import SigmaModel.Proofs.Mob.RadialReduction.TupleOffsets

/-! L5192–L5240. Apply the two-stage transport to the literal tuple of offsets. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem transport_offsets (p : ℝ≥0) (hp : 2 ≤ p) (d : ℕ) :
    ∃ C₀ > (0:ℝ), ∀ {n L l i c : ℕ} [NeZero L] (_hd : 0 < d) (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (B U E Q₁ Cd acc T : ℝ) (R : ℕ) (periods : Set TuplePeriod),
      let j := i+c
      ∀ (_h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R
          (Finset.Ico l j) periods) (_hli : l ≤ i), 24^d ≤ c →
      ∀ (F : ∀ x : Lattice, LocalTest
          (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l))) n 1 1 B)
        (y : Fin 2 → Fin (L^c)) (τ : Fin d → Fin 2 → Fin (L^i)) (e : ℝ), 0 ≤ e →
      (∀ t ∈ periods, C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
        Real.sqrt t.cells.card + (d:ℝ)*E) ≤ e) →
      ∃ G : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n d 1 ((d:ℝ)*B),
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (J : Fin d → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              ((∏ a : Fin d, (F (cellOffset (cellOffset 0 y) (τ a))).test
                (fun v => q ⟨l,by omega⟩
                  ((t.X.per l).proj (tupleShift φ L j l x+v.1))) (fun _ => J a)) -
              G.test (fun v => q ⟨j,by omega⟩ ((t.X.per j).proj (x+v.1))) J))
              (((i-l:ℕ)+c:ℝ)*e) := by
  classical
  obtain ⟨C,hC,hTransport⟩ := transport_on_periods p hp d
  refine ⟨C,hC,?_⟩
  intro n L l i c _ hd hn φ hL b β Ag B U E Q₁ Cd acc T R periods j h hli hc F y τ e he hrate
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hli
  have hL₀ : 0 < L := by omega
  let o₀ := fun a => ancestor (fun _ => ordinaryGrid φ L) 0 (cellOffset (cellOffset 0 y) (τ a)) l
  obtain ⟨hc₀,hterminal,ho,ho'⟩ := tuple_offsets hL₀ (show l ≤ l+m by omega) φ y τ
  simp only [Nat.add_sub_cancel_left] at hc₀ ho ho'
  obtain ⟨G,hG⟩ := hTransport (start := l) (m := m) (c := c) hd hn φ hL b β Ag
    B U E Q₁ Cd acc T R periods h hc o₀ (cellOffset 0 y) hc₀ hterminal ho ho'
    (fun a => F (cellOffset (cellOffset 0 y) (τ a))) e he hrate
  refine ⟨G,fun t ht hj J => ?_⟩
  dsimp only [j]
  simpa only [Nat.add_sub_cancel_left] using hG t ht hj J

end SigmaModel.MobRadialReduction
