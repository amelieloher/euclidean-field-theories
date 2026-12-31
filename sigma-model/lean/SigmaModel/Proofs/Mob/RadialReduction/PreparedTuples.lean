module

public import SigmaModel.Proofs.Mob.RadialReduction.OffsetTransport
public import SigmaModel.Proofs.Mob.RadialReduction.FinalBudgets

/-! L5192–L5240. The short tuple telescope, uniformly for the polynomial ranks. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem prepared_tuples (p : ℝ≥0) (hp : 2 ≤ p) (r : ℕ) (M Cd cLog : ℝ)
    (hM : 2 < M) (hCd : 0 ≤ Cd) (hcLog : 0 ≤ cLog) :
    ∃ Ctuple : ℝ, 0 ≤ Ctuple ∧ ∀ {n L l i c : ℕ} [NeZero L] (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (bstar : ℝ) (_hb : 16 ≤ bstar) (R : ℕ) (periods : Set TuplePeriod),
      let j := i+c
      let d := 2*r+1
      let acc := M+20
      let Tail := (bstar/2)^(-acc)
      ∀ (_hli : l ≤ i), 24^d ≤ c →
      ((i-l:ℕ):ℝ)+c ≤ cLog*Real.log bstar →
      (∀ t ∈ periods, j ≤ t.k ∧ bstar^(M+10) ≤ (L:ℝ)^(t.k-j) ∧
        ∃ a, t.cells = spinDescendants (L^(t.k-j)) a none) →
      (∀ rank ≤ d, TupleTransportBounds n L rank j φ b β Ag p (2*bstar)
        (Cd*((rank:ℝ)*(2*bstar))) (Cd*(bstar/2)^(-acc)*(1+(rank:ℝ)*(2*bstar))+2*Tail)
        (2*bstar) Cd acc Tail R (Finset.Ico l j) periods) →
      ∀ (F : ∀ x : Lattice, LocalTest
          (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l))) n 1 1 1)
        (y : Fin 2 → Fin (L^c)) (jdeg : Fin (r+1)) (τ : Fin (2*jdeg.val+1) → Fin 2 → Fin (L^i)),
        ∃ G : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n (2*jdeg.val+1) 1 ((d:ℝ)*(2*bstar)),
          ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (J : Fin (2*jdeg.val+1) → Fin n),
            SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
              (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
                ((∏ a : Fin (2*jdeg.val+1), (F (cellOffset (cellOffset 0 y) (τ a))).test
                  (fun v => q ⟨l,by omega⟩
                    ((t.X.per l).proj (tupleShift φ L j l x+v.1))) (fun _ => J a)) -
                G.test (fun v => q ⟨j,by omega⟩ ((t.X.per j).proj (x+v.1))) J))
                (Ctuple*bstar^(-M-3)) := by
  classical
  choose Ctr hCtr hTransport using fun jdeg : Fin (r+1) =>
    transport_offsets p hp (2*jdeg.val+1)
  choose Kerr hKerr hErr using fun jdeg : Fin (r+1) =>
    tuple_error_budget M (Ctr jdeg) Cd (2*jdeg.val+1) hM (hCtr jdeg) hCd
  obtain ⟨Ke,hKe,hKbound⟩ := finite_upper_bound Kerr
  let Ctuple := 2*cLog*Ke
  refine ⟨Ctuple,by dsimp [Ctuple]; positivity,?_⟩
  intro n L l i c _ hn φ hL b β Ag bstar hb R periods j d acc Tail hli hc hlen hgap
    hBounds F y jdeg τ
  let rank := 2*jdeg.val+1
  have hrank : rank ≤ d := by dsimp [rank,d]; have := jdeg.isLt; omega
  have hc' : 24^rank ≤ c := (pow_le_pow_right₀ (by decide : 1 ≤ (24:ℕ)) hrank).trans hc
  have hb₁ : 1 ≤ bstar := by linarith
  let eStep := 2*Ke*bstar^(-M-4)
  have heStep : 0 ≤ eStep := by dsimp [eStep]; positivity
  have hRate (t : TuplePeriod) (ht : t ∈ periods) :
      Ctr jdeg*(Real.sqrt ((rank:ℝ)*(Cd*((rank:ℝ)*(2*bstar)))*((rank:ℝ)*(2*bstar)))*
        ((rank:ℝ)*(2*bstar))/Real.sqrt t.cells.card+
        (rank:ℝ)*(Cd*(bstar/2)^(-acc)*(1+(rank:ℝ)*(2*bstar))+2*Tail)) ≤ eStep := by
    obtain ⟨_,hgap',corner,hcells⟩ := hgap t ht
    have hCard : Real.sqrt t.cells.card = (L:ℝ)^(t.k-j) := by
      rw [hcells,SpinMeanProof.descendants_card]
      simp only [Option.isNone_none,↓reduceIte,Nat.cast_pow,Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg (by positivity)]
    rw [hCard]
    have hh := hErr jdeg bstar ((L:ℝ)^(t.k-j)) (by linarith) (by positivity)
    have hacc : -acc = -M-20 := by dsimp [acc]; ring
    dsimp only [Tail]
    rw [hacc]
    refine hh.trans ?_
    calc
      _ ≤ Ke*(bstar^6/(L:ℝ)^(t.k-j)+bstar^(-M-5)) :=
        mul_le_mul_of_nonneg_right (hKbound jdeg) (by positivity)
      _ ≤ Ke*(2*bstar^(-M-4)) :=
        mul_le_mul_of_nonneg_left (gap_error hb₁ hgap') hKe.le
      _ = eStep := by dsimp [eStep]; ring
  let F' (x : Lattice) : LocalTest
      (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l) (spinRadius 1 (b l)))
      n 1 1 (2*bstar) :=
    ⟨(F x).test,(F x).smooth,(F x).equivariant,(F x).bound,
      fun q y => ((F x).derivative q y).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨G,hG⟩ := hTransport jdeg (n := n) (L := L) (l := l) (i := i) (c := c)
      (by omega) hn φ hL b β Ag (2*bstar)
      (Cd*((rank:ℝ)*(2*bstar))) (Cd*(bstar/2)^(-acc)*(1+(rank:ℝ)*(2*bstar))+2*Tail)
      (2*bstar) Cd acc Tail R periods (hBounds rank hrank) hli hc' F' y τ eStep heStep hRate
  let G' : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n rank 1 ((d:ℝ)*(2*bstar)) :=
    ⟨G.test,G.smooth,G.equivariant,G.bound,
      fun q z => (G.derivative q z).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hrank) (by positivity)))⟩
  refine ⟨G',fun t ht hj J => ?_⟩
  have hh := hG t ht hj J
  have he := interval_error (M := M) hb₁ hKe.le hcLog (i-l+c)
    (by push_cast; exact hlen)
  exact ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal (by
    simpa only [Nat.cast_add] using he))⟩

end SigmaModel.MobRadialReduction
