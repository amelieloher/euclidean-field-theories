module

public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Drift.Schur.Grid

/-!
# Descendant cell counts
L3620–L3623. The fibres of the projected ancestor map on a square or line
have at most the cardinality of the corresponding subcell.
-/

public section

namespace SigmaModel.SpinMeanProof

open Classical
open scoped BigOperators Matrix

noncomputable section

private def cellPoint {d : ℕ} (Y : Lattice) (u : Fin 2 → Fin d) : Lattice :=
  fun v => (d : ℤ) * Y v + u v

private theorem cellPoint_injective {d : ℕ} (Y : Lattice) :
    Function.Injective (cellPoint (d := d) Y) := by
  intro u v h
  funext a
  apply Fin.ext
  have he := congrFun h a
  simp only [cellPoint] at he
  omega

theorem offsets_card (d : ℕ) (line : Option (Fin 2 × Fin d)) :
    (spinCellOffsets d line).card = if line.isNone then d ^ 2 else d := by
  cases line with
  | none => simp [spinCellOffsets]
  | some line =>
    obtain ⟨a,v⟩ := line
    have hne : 1 - a ≠ a := by fin_cases a <;> decide
    have he (i : Fin 2) : i = a ∨ i = 1 - a := by fin_cases i <;> fin_cases a <;> decide
    have hcard : (spinCellOffsets d (some (a,v))).card = (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij (fun u _ => u (1-a)) (by simp) ?_ ?_
      · intro u hu w hw h
        have hu' : u a = v := (Finset.mem_filter.mp hu).2
        have hw' : w a = v := (Finset.mem_filter.mp hw).2
        funext i
        rcases he i with rfl | rfl
        · exact hu'.trans hw'.symm
        · exact h
      · intro z _
        refine ⟨fun i => if i = a then v else z, ?_, ?_⟩
        · simp [spinCellOffsets]
        · simp [hne]
    simpa using hcard

theorem descendants_card (d : ℕ) (Y : Lattice) (line : Option (Fin 2 × Fin d)) :
    (spinDescendants d Y line).card = if line.isNone then d ^ 2 else d := by
  change ((spinCellOffsets d line).image (cellPoint Y)).card = _
  rw [Finset.card_image_of_injective _ (cellPoint_injective Y), offsets_card]

theorem descendants_nonempty {d : ℕ} (hd : 0 < d) (Y : Lattice)
    (line : Option (Fin 2 × Fin d)) : (spinDescendants d Y line).Nonempty := by
  rw [← Finset.card_pos, descendants_card]
  split <;> positivity

private theorem ordinary_index (φ : ℝ → ℝ) {d : ℕ} (hd : 0 < d) (x : Lattice)
    (a : Fin 2) : (ordinaryGrid φ d).index x a = x a / (d : ℤ) := by
  let q : Lattice := fun v => x v / (d : ℤ)
  let r : Lattice := fun v => x v % (d : ℤ)
  have hr : r ∈ (ordinaryGrid φ d).block :=
    (ObsGrid.ordinary_mem_block φ hd _).mpr fun v =>
      ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have hx : x = r + (ordinaryGrid φ d).mat *ᵥ q := by
    funext v
    rw [Pi.add_apply, DriftSchur.ordinaryMat_apply]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hl := ordinaryGrid_isLawful φ hd
  have h := congrFun (hl.index_add r q) a
  rw [← hx, (ObsGrid.mem_block_iff_index hl _).mp hr, zero_add] at h
  exact h

theorem ancestor_coord (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L)
    (k m : ℕ) (x : Lattice) (a : Fin 2) :
    ancestor (fun _ => ordinaryGrid φ L) k x m a = x a / (L ^ m : ℕ) := by
  rw [LiftBandFine.ancestor_pow φ hL, ordinary_index φ (pow_pos hL _) ]

theorem descendant_ancestor {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {k m : ℕ} {Y x : Lattice} {line : Option (Fin 2 × Fin (L ^ m))}
    (hx : x ∈ spinDescendants (L ^ m) Y line) :
    ancestor (fun _ => ordinaryGrid φ L) k x m = Y := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  funext a
  rw [ancestor_coord φ hL]
  rw [add_comm, Int.add_mul_ediv_left _ _ (by positivity), Int.ediv_eq_zero_of_lt_abs]
  · simp
  · positivity
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (u a).isLt

private theorem proj_inj_descendants {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m : ℕ} (hm : k + m ≤ j) (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ m))) :
    Set.InjOn (X.per k).proj (spinDescendants (L ^ m) Y line) := by
  intro x hx z hz he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
  have hker : (X.per k).proj (cellPoint Y u - cellPoint Y v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he
  obtain ⟨w, _, hw⟩ := (LiftBandFine.coarse_pow φ L X hX k m hm _).mp hker
  apply congrArg (cellPoint Y)
  funext a
  apply Fin.ext
  have ha := congrFun hw a
  simp only [Pi.sub_apply, DriftSchur.ordinaryMat_apply, cellPoint] at ha
  have hd : (0 : ℤ) < (L ^ m : ℕ) := by exact_mod_cast pow_pos hL m
  have hu : (0 : ℤ) ≤ (u a : ℕ) := by positivity
  have hv : (0 : ℤ) ≤ (v a : ℕ) := by positivity
  have hu' : ((u a : ℕ) : ℤ) < (L ^ m : ℕ) := by exact_mod_cast (u a).isLt
  have hv' : ((v a : ℕ) : ℤ) < (L ^ m : ℕ) := by exact_mod_cast (v a).isLt
  have he' : ((u a : ℕ) : ℤ) = (v a : ℕ) + (L ^ m : ℕ) * w a := by linarith
  have hdiv := congrArg (fun t : ℤ => t / (L ^ m : ℕ)) he'
  rw [Int.add_mul_ediv_left _ _ hd.ne',
    Int.ediv_eq_zero_of_lt_abs hu (by rwa [abs_of_pos hd]),
    Int.ediv_eq_zero_of_lt_abs hv (by rwa [abs_of_pos hd]), zero_add] at hdiv
  have hw0 : w a = 0 := hdiv.symm
  rw [hw0, mul_zero, add_zero] at he'
  exact_mod_cast he'

private def remainder (a : ℕ) (ha : 0 < a) (x : Lattice) : Fin 2 → Fin a :=
  fun v => ⟨(x v % (a : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (Int.emod_lt_of_pos _ (by positivity))⟩

private theorem remainder_inj {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m h : ℕ} (hm : m ≤ h) (hh : k + h ≤ j)
    {Y x z : Lattice} {line : Option (Fin 2 × Fin (L ^ h))}
    (hx : x ∈ spinDescendants (L ^ h) Y line)
    (hz : z ∈ spinDescendants (L ^ h) Y line)
    (he : (X.per (k + m)).proj (ancestor (fun _ => ordinaryGrid φ L) k x m) =
      (X.per (k + m)).proj (ancestor (fun _ => ordinaryGrid φ L) k z m))
    (hr : remainder (L ^ m) (pow_pos hL _) x = remainder (L ^ m) (pow_pos hL _) z) :
    x = z := by
  apply proj_inj_descendants hL hX hh Y line hx hz
  have hdiff : x - z = (ordinaryGrid φ (L ^ m)).mat *ᵥ
      (ancestor (fun _ => ordinaryGrid φ L) k x m -
        ancestor (fun _ => ordinaryGrid φ L) k z m) := by
    funext a
    have hr' := congrArg (fun f : Fin 2 → Fin (L ^ m) => (f a).val) hr
    simp only [remainder] at hr'
    have hx' := Int.emod_nonneg (x a) (by positivity : (↑(L ^ m) : ℤ) ≠ 0)
    have hz' := Int.emod_nonneg (z a) (by positivity : (↑(L ^ m) : ℤ) ≠ 0)
    have hr'' : x a % (L ^ m : ℕ) = z a % (L ^ m : ℕ) := by omega
    rw [Pi.sub_apply, DriftSchur.ordinaryMat_apply, Pi.sub_apply,
      ancestor_coord φ hL, ancestor_coord φ hL, mul_sub]
    linarith [Int.emod_add_mul_ediv (x a) (L ^ m : ℕ),
      Int.emod_add_mul_ediv (z a) (L ^ m : ℕ)]
  have hker := (LiftBandFine.coarse_pow φ L X hX k m (by omega) (x-z)).mpr
    ⟨_, by rwa [map_sub, sub_eq_zero], hdiff⟩
  rwa [map_sub, sub_eq_zero] at hker

theorem descendant_fibre_card_le {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m h : ℕ} (hm : m ≤ h) (hh : k + h ≤ j)
    (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ h))) (y : X.Grp (k + m)) :
    let S := spinDescendants (L ^ h) Y line
    let fibre := S.filter (fun x =>
      (X.per (k + m)).proj (ancestor (fun _ => ordinaryGrid φ L) k x m) = y)
    fibre.card ≤ if line.isNone then (L ^ m) ^ 2 else L ^ m := by
  intro S fibre
  have hinj (x z : Lattice) (hx : x ∈ fibre) (hz : z ∈ fibre)
      (he : remainder (L ^ m) (pow_pos hL _) x = remainder (L ^ m) (pow_pos hL _) z) :
      x = z :=
    remainder_inj hL hX hm hh (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hz).1
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
  cases line with
  | none =>
    have hb := Finset.card_le_card_of_injOn (s := fibre)
      (t := (Finset.univ : Finset (Fin 2 → Fin (L ^ m))))
      (remainder (L ^ m) (pow_pos hL _)) (by simp [Set.MapsTo])
      (fun x hx z hz he => hinj x z hx hz he)
    simpa using hb
  | some line =>
    obtain ⟨a,v⟩ := line
    have he (i : Fin 2) : i = a ∨ i = 1 - a := by fin_cases i <;> fin_cases a <;> decide
    have hcoord (x : Lattice) (hx : x ∈ fibre) :
        x a = (L ^ h : ℕ) * Y a + (v : ℕ) := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      have huv : u a = v := (Finset.mem_filter.mp hu).2
      simp [huv]
    have hb := Finset.card_le_card_of_injOn (s := fibre)
      (t := (Finset.univ : Finset (Fin (L ^ m))))
      (fun x => remainder (L ^ m) (pow_pos hL _) x (1-a))
      (by simp [Set.MapsTo]) ?_
    · simpa using hb
    · intro x hx z hz hrem
      apply hinj x z hx hz
      funext i
      rcases he i with rfl | rfl
      · apply Fin.ext
        simp only [remainder, hcoord x hx, hcoord z hz]
      · exact hrem

/-- The weighted arithmetic average on a finite set, represented as a finitely
supported coefficient array. -/
def averageCoefficients {ι : Type*} (S : Finset ι) (z : ι → ℝ) : ι →₀ ℝ :=
  Finsupp.onFinset S (fun x => if x ∈ S then (S.card : ℝ)⁻¹ * z x else 0)
    (by intro x hx; by_contra! h; exact hx (by simp [h]))

theorem averageCoefficients_sum {ι E : Type*} [AddCommMonoid E]
    (S : Finset ι) (z : ι → ℝ) (f : ι → ℝ → E)
    (hf : ∀ x, f x 0 = 0) :
    (averageCoefficients S z).sum f = ∑ x ∈ S, f x ((S.card : ℝ)⁻¹ * z x) := by
  unfold averageCoefficients
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun x _ => hf x)]
  exact Finset.sum_congr rfl fun x hx => by simp [hx]

theorem averageCoefficients_support {ι : Type*} (S : Finset ι) (z : ι → ℝ) :
    (averageCoefficients S z).support ⊆ S :=
  Finsupp.support_onFinset_subset

private theorem cell_card_ratio {L : ℕ} (hL : 0 < L) {m h : ℕ} (hm : m ≤ h)
    (line : Option (Fin 2 × Fin (L ^ h))) (Y : Lattice) :
    ((if line.isNone then (L ^ m) ^ 2 else L ^ m : ℕ) : ℝ) /
      (spinDescendants (L ^ h) Y line).card ≤ (L : ℝ) ^ m / (L : ℝ) ^ h := by
  rw [descendants_card]
  cases line with
  | none =>
    simp only [Option.isNone_none, ite_true, Nat.cast_pow]
    rw [← div_pow]
    have hz : (L : ℝ)^m / (L : ℝ)^h ≤ 1 :=
      (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by exact_mod_cast hL) hm)
    nlinarith [mul_nonneg (show 0 ≤ (L : ℝ)^m / (L : ℝ)^h by positivity) (sub_nonneg.mpr hz)]
  | some a => simp

/-- The absolute mass and square sum of descendant coefficients, L3621. -/
theorem descendant_mass {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {X : TorusChain} {j : ℕ} (hX : X.IsCompatible (fun _ => ordinaryGrid φ L) j)
    {k m h : ℕ} (hm : m ≤ h) (hh : k + h ≤ j)
    (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ h))) (z : Lattice → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hz : ∀ x ∈ spinDescendants (L ^ h) Y line, |z x| ≤ A) :
    let S := spinDescendants (L ^ h) Y line
    let c := averageCoefficients S z
    let Γ := spinAncestorMass (X.per (k+m)) (fun _ => ordinaryGrid φ L) k m c
    c.sum (fun _ v => |v|) ≤ A ∧
      Real.sqrt (∑ y, Γ y ^ 2) ≤ A * Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) := by
  intro S c Γ
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (descendants_nonempty (pow_pos hL _) Y line)
  have hcoef (x : Lattice) (hx : x ∈ S) : |(S.card : ℝ)⁻¹ * z x| ≤ (S.card : ℝ)⁻¹ * A := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hz x hx) (by positivity)
  have htotal : c.sum (fun _ v => |v|) ≤ A := by
    dsimp only [c]
    rw [averageCoefficients_sum _ _ _ (by simp)]
    calc
      _ ≤ ∑ x ∈ S, (S.card : ℝ)⁻¹ * A := Finset.sum_le_sum fun x hx => hcoef x hx
      _ = A := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  refine ⟨htotal, ?_⟩
  let f := fun x => (X.per (k+m)).proj (ancestor (fun _ => ordinaryGrid φ L) k x m)
  have hΓ (y : X.Grp (k+m)) :
      Γ y = ∑ x ∈ S.filter (fun x => f x = y), |(S.card : ℝ)⁻¹ * z x| := by
    dsimp only [Γ, spinAncestorMass, c]
    rw [averageCoefficients_sum _ _ _ (by simp), Finset.sum_filter]
  have hΓpos y : 0 ≤ Γ y := by rw [hΓ]; positivity
  have hSum : ∑ y, Γ y = c.sum (fun _ v => |v|) := by
    simp_rw [hΓ]
    rw [Finset.sum_fiberwise S f (fun x => |(S.card : ℝ)⁻¹ * z x|)]
    exact (averageCoefficients_sum S z (fun _ v => |v|) (by simp)).symm
  let R := (L : ℝ)^m / (L : ℝ)^h
  have hmax (y : X.Grp (k+m)) : Γ y ≤ A * R := by
    rw [hΓ]
    calc
      _ ≤ ∑ x ∈ S.filter (fun x => f x = y), (S.card : ℝ)⁻¹ * A :=
        Finset.sum_le_sum fun x hx => hcoef x (Finset.mem_filter.mp hx).1
      _ = A * ((S.filter (fun x => f x = y)).card / (S.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ A * R := by
        apply mul_le_mul_of_nonneg_left _ hA
        refine le_trans (div_le_div_of_nonneg_right ?_ hS.le)
          (cell_card_ratio hL hm line Y)
        exact_mod_cast descendant_fibre_card_le hL hX hm hh Y line y
  have hsq : ∑ y, Γ y ^ 2 ≤ (A * R) * A := by
    calc
      _ ≤ ∑ y, (A * R) * Γ y := Finset.sum_le_sum fun y _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hmax y) (hΓpos y)
      _ ≤ _ := by
        rw [← Finset.mul_sum, hSum]
        exact mul_le_mul_of_nonneg_left htotal (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R)]
  exact hsq.trans_eq (by ring)

end

end SigmaModel.SpinMeanProof
