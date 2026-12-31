module

public import SigmaModel.Statements.Cost.Higher
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Close child tuples

Proof of `CostHigherTupleCount` (L4776). Count displacements in units of the child side.
-/

public section

namespace SigmaModel

private theorem childOffset_dvd {R v : ℕ} (h : v ∣ R) (x : ZMod R) (i j : ℕ) :
    (v : ℤ) ∣ ((x + (↑(v * i) : ZMod R)) - (x + ↑(v * j))).valMinAbs := by
  let d := ((x + (↑(v * i) : ZMod R)) - (x + ↑(v * j))).valMinAbs
  change (v : ℤ) ∣ d
  have hd : (d : ZMod R) = ((v : ℤ) * ((i : ℤ) - j) : ℤ) := by
    dsimp [d]
    rw [ZMod.coe_valMinAbs]
    push_cast
    ring
  have hdiv : (v : ℤ) ∣ ((v : ℤ) * ((i : ℤ) - j)) - d :=
    dvd_trans (by exact_mod_cast h) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hd)
  simpa using dvd_sub (dvd_mul_right (v : ℤ) ((i : ℤ) - j)) hdiv

private theorem offset_mem_interval {v q : ℕ} {d : ℤ} (hv : 0 < v)
    (hd : (v : ℤ) ∣ d) (hb : d.natAbs ≤ 4 * (v * q)) :
    d / (v : ℤ) ∈ Finset.Icc (-(4 * (q : ℤ))) (4 * (q : ℤ)) := by
  have hmul := Int.ediv_mul_cancel hd
  have habs : (d / (v : ℤ)).natAbs * v = d.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul
  have hbound : (d / (v : ℤ)).natAbs ≤ 4 * q := by
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [habs]
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hb
  rw [Finset.mem_Icc]
  omega

private theorem childCast_injective {R m v : ℕ} (hm : v * m ≤ R) (hv : 0 < v) :
    Function.Injective (fun z : Fin m => (↑(v * z.val) : ZMod R)) := by
  intro x y h
  have hx : v * x.val < R := (Nat.mul_lt_mul_of_pos_left x.isLt hv).trans_le hm
  have hy : v * y.val < R := (Nat.mul_lt_mul_of_pos_left y.isLt hv).trans_le hm
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hv he)

private def childCorner {R m : ℕ} (a : Site R R) (v : ℕ) (z : Fin m × Fin m) :
    Site R R := a + ((↑(v * z.1.val) : ZMod R), (↑(v * z.2.val) : ZMod R))

private theorem childCorner_injective {R m v : ℕ} (a : Site R R)
    (hm : v * m ≤ R) (hv : 0 < v) : Function.Injective (@childCorner R m a v) := by
  intro z z' h
  have he := add_left_cancel (show
    a + ((↑(v * z.1.val) : ZMod R), (↑(v * z.2.val) : ZMod R)) =
      a + ((↑(v * z'.1.val) : ZMod R), (↑(v * z'.2.val) : ZMod R)) from h)
  exact Prod.ext (childCast_injective hm hv (congrArg Prod.fst he))
    (childCast_injective hm hv (congrArg Prod.snd he))

private theorem pair_count_mul {R m v q s : ℕ} (a : Site R R) (hm : v * m ≤ R)
    (hv : 0 < v) (hdvd : v ∣ R) (i j : Fin s) (hij : i ≠ j) :
    let B := Fin m × Fin m
    let close := (Finset.univ : Finset (Fin s → B)).filter fun Z =>
      siteMaxDist (childCorner a v (Z i)) (childCorner a v (Z j)) ≤ 4 * (v * q)
    close.card * m ^ 2 ≤ (m ^ 2) ^ s * (8 * q + 1) ^ 2 := by
  classical
  dsimp only
  let B := Fin m × Fin m
  let close := (Finset.univ : Finset (Fin s → B)).filter fun Z =>
    siteMaxDist (childCorner a v (Z i)) (childCorner a v (Z j)) ≤ 4 * (v * q)
  let J := Finset.Icc (-(4 * (q : ℤ))) (4 * (q : ℤ))
  let d₁ (Z : Fin s → B) :=
    ((childCorner a v (Z i)).1 - (childCorner a v (Z j)).1).valMinAbs
  let d₂ (Z : Fin s → B) :=
    ((childCorner a v (Z i)).2 - (childCorner a v (Z j)).2).valMinAbs
  have h₁ (Z : Fin s → B) : (v : ℤ) ∣ d₁ Z :=
    childOffset_dvd hdvd a.1 (Z i).1.val (Z j).1.val
  have h₂ (Z : Fin s → B) : (v : ℤ) ∣ d₂ Z :=
    childOffset_dvd hdvd a.2 (Z i).2.val (Z j).2.val
  let encode (p : (Fin s → B) × B) :=
    (Function.update p.1 j p.2, (d₁ p.1 / (v : ℤ), d₂ p.1 / (v : ℤ)))
  have hc := Finset.card_le_card_of_injOn
    (s := close ×ˢ Finset.univ) (t := Finset.univ ×ˢ (J ×ˢ J)) encode ?_ ?_
  · have hJ : J.card = 8 * q + 1 := by
      dsimp [J]
      rw [Int.card_Icc]
      omega
    change close.card * m ^ 2 ≤ _
    simpa [hJ, B, Fintype.card_fun, pow_two] using hc
  · intro p hp
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hmax : max (d₁ p.1).natAbs (d₂ p.1).natAbs ≤ 4 * (v * q) := hb
    rw [max_le_iff] at hmax
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨offset_mem_interval hv (h₁ _) hmax.1, offset_mem_interval hv (h₂ _) hmax.2⟩⟩
  · rintro ⟨Z, x⟩ _ ⟨Z', x'⟩ _ he
    have hup : Function.update Z j x = Function.update Z' j x' := congrArg Prod.fst he
    have hout (k : Fin s) (hk : k ≠ j) : Z k = Z' k := by
      simpa only [Function.update_of_ne hk] using congrFun hup k
    have hx : x = x' := by simpa using congrFun hup j
    have hd₁ := congrArg (fun p => p.2.1) he
    have hd₂ := congrArg (fun p => p.2.2) he
    change d₁ Z / (v : ℤ) = d₁ Z' / (v : ℤ) at hd₁
    change d₂ Z / (v : ℤ) = d₂ Z' / (v : ℤ) at hd₂
    have he₁ : d₁ Z = d₁ Z' := by
      simpa only [Int.ediv_mul_cancel (h₁ _)] using congrArg (fun d => d * (v : ℤ)) hd₁
    have he₂ : d₂ Z = d₂ Z' := by
      simpa only [Int.ediv_mul_cancel (h₂ _)] using congrArg (fun d => d * (v : ℤ)) hd₂
    have hc₁ := congrArg (fun d : ℤ => (d : ZMod R)) he₁
    have hc₂ := congrArg (fun d : ℤ => (d : ZMod R)) he₂
    simp only [d₁, d₂, ZMod.coe_valMinAbs, hout i hij, sub_right_inj] at hc₁ hc₂
    have hj := childCorner_injective a hm hv (Prod.ext hc₁ hc₂)
    exact Prod.ext (funext fun k => if hk : k = j then hk ▸ hj else hout k hk) hx

private theorem close_count_mul {R m v q s : ℕ} (a : Site R R) (hm : v * m ≤ R)
    (hv : 0 < v) (hdvd : v ∣ R) :
    let B := Fin m × Fin m
    let close := (Finset.univ : Finset (Fin s → B)).filter fun Z =>
      ∃ i j : Fin s, i ≠ j ∧
        siteMaxDist (childCorner a v (Z i)) (childCorner a v (Z j)) ≤ 4 * (v * q)
    close.card * m ^ 2 ≤ s ^ 2 * ((m ^ 2) ^ s * (8 * q + 1) ^ 2) := by
  classical
  dsimp only
  let I := (Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1 ≠ p.2
  let hit (p : Fin s × Fin s) :=
    (Finset.univ : Finset (Fin s → Fin m × Fin m)).filter fun Z =>
      siteMaxDist (childCorner a v (Z p.1)) (childCorner a v (Z p.2)) ≤ 4 * (v * q)
  have hI : I.card ≤ s ^ 2 := by
    simpa [pow_two] using Finset.card_le_univ I
  have hsub : ((Finset.univ : Finset (Fin s → Fin m × Fin m)).filter fun Z =>
      ∃ i j : Fin s, i ≠ j ∧
        siteMaxDist (childCorner a v (Z i)) (childCorner a v (Z j)) ≤
          4 * (v * q)) ⊆ I.biUnion hit := by
    intro Z hZ
    obtain ⟨i, j, hij, hdist⟩ := (Finset.mem_filter.mp hZ).2
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
  calc
    _ ≤ (I.biUnion hit).card * m ^ 2 :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ I, (hit p).card) * m ^ 2 :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ I, (m ^ 2) ^ s * (8 * q + 1) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p hp =>
        pair_count_mul a hm hv hdvd p.1 p.2 (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      simpa using Nat.mul_le_mul_right ((m ^ 2) ^ s * (8 * q + 1) ^ 2) hI

theorem CostHigherTupleCount.proof : CostHigherTupleCount.Stmt := by
  classical
  intro s
  refine ⟨81 * (s : ℝ) ^ 2, by positivity, ?_⟩
  intro R u v W _ hR hv hvW hWu huR a
  dsimp only
  have hu : 0 < u := Nat.pos_of_dvd_of_pos huR (by omega)
  have hvu : v ∣ u := hvW.trans ((Nat.dvd_mul_left W 2).trans hWu)
  have hvR := hvu.trans huR
  let m := u / v
  let q := W / v
  have hum : u = v * m := by
    simpa [m, Nat.mul_comm] using (Nat.div_mul_cancel hvu).symm
  have hWq : W = v * q := by
    simpa [q, Nat.mul_comm] using (Nat.div_mul_cancel hvW).symm
  have hm : 0 < m := by
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at hum
    omega
  have hq : 0 < q := by
    by_contra! hq
    have hW : W = 0 := by simpa [Nat.eq_zero_of_le_zero hq] using hWq
    simp [hW, Nat.ne_of_gt hu] at hWu
  let close := (Finset.univ : Finset (Fin s → Fin m × Fin m)).filter fun Z =>
    ∃ i j : Fin s, i ≠ j ∧ siteMaxDist (childCorner a v (Z i)) (childCorner a v (Z j)) ≤ 4 * W
  change (close.card : ℝ) ≤ _
  have hc :
      (close.card : ℝ) * (m : ℝ) ^ 2 ≤
        (s : ℝ) ^ 2 * (((m : ℝ) ^ 2) ^ s * (8 * (q : ℝ) + 1) ^ 2) := by
    exact_mod_cast (show close.card * m ^ 2 ≤ s ^ 2 * ((m ^ 2) ^ s * (8 * q + 1) ^ 2) by
      simpa only [close, hWq] using
        close_count_mul (m := m) (v := v) (q := q) (s := s) a
          (hum ▸ Nat.le_of_dvd (by omega : 0 < R) huR) hv hvR)
  have hratio : (W : ℝ) / u = (q : ℝ) / m := by
    rw [hWq, hum]
    push_cast
    field_simp
  have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsquare : (8 * (q : ℝ) + 1) ^ 2 ≤ 81 * (q : ℝ) ^ 2 := by
    calc
      _ ≤ (9 * (q : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  rw [hratio]
  change (close.card : ℝ) ≤ 81 * (s : ℝ) ^ 2 * ((q : ℝ) / m) ^ 2 * ((m : ℝ) ^ 2) ^ s
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_pow]
  replace hc := (le_div_iff₀ (pow_pos hmr 2)).2 hc
  calc
    _ ≤ (s : ℝ) ^ 2 * (((m : ℝ) ^ 2) ^ s * (8 * (q : ℝ) + 1) ^ 2) /
        (m : ℝ) ^ 2 := hc
    _ ≤ (s : ℝ) ^ 2 * (((m : ℝ) ^ 2) ^ s * (81 * (q : ℝ) ^ 2)) /
        (m : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

end SigmaModel
