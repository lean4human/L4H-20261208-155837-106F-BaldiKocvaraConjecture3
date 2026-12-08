-- trureturing-ref: 04381babe019ea5fedd5b1f763512b3abfc10ef7
import Target
import D5.S3.QuadraticForms.PutinarDegree.BoxCounterexample

open D5.S3.QuadraticForms.PutinarDegree.BoxFamily
open D5.S3.QuadraticForms.PutinarDegree.BoxBoundaryMargin
open D5.S3.QuadraticForms.PutinarDegree.BoxGrowth
open D5.S3.QuadraticForms.PutinarDegree.BoxCounterexample
open Filter MvPolynomial
open scoped BigOperators Topology

private theorem box_beta_agrees {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    bkBeta boxGenerators (boxFamily ε δ) = boxBeta ε δ := by
  let p := boxFamily ε δ
  let L := bkCoeffL1 p
  have hL : 1 ≤ L := by
    change 1 ≤ coeffL1 (boxFamily ε δ)
    rw [box_family_coeff_l1 hε.le hδ.le]
    linarith [abs_nonneg (ε - 1)]
  have hLpos : 0 < L := by linarith
  let b : ℝ := min 1 (2 * ε) / L
  have hb0 : 0 ≤ b := div_nonneg (le_min zero_le_one (by linarith)) hLpos.le
  have hb1 : b ≤ 1 := (div_le_iff₀ hLpos).mpr (by
    rw [one_mul]
    exact (min_le_left _ _).trans hL)
  have hbL : b * L = min 1 (2 * ε) := div_mul_cancel₀ _ hLpos.ne'
  have hzero : bkZeros boxGenerators p = {0} := box_zero_set_eq_singleton hε hδ
  have hadm : bkAdmissible boxGenerators p 0 {2} boxZUnit :=
    (box_admissible_origin ε δ _ _).mpr ⟨rfl, rfl⟩
  have hlocal : bkLocalMarginAtLeast boxGenerators p 0 {2} boxZUnit b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hs hw
      have hw0 := hs 0 (by decide)
      have hw1 := hs 1 (by decide)
      change boxSquaredNorm w = 1 at hw
      have hw2 : w 2 ^ 2 = 1 := by
        simpa [boxSquaredNorm, Fin.sum_univ_three, hw0, hw1] using hw
      change b ≤ Real.sqrt (boxSquaredNorm (boxNormal 0 {2} w))
      rw [boxNormal, Finset.sum_singleton, box_gradient_generator_z]
      simpa [boxSquaredNorm, Fin.sum_univ_three,
        boxZUnit, Matrix.cons_val, smul_eq_mul, hw2] using hb1
    · intro j hj
      rcases Finset.mem_singleton.mp hj with rfl
      change b * L ≤ boxZUnit 2
      rw [hbL]
      simp [boxZUnit, Matrix.cons_val]
    · intro v ht hv
      change boxSquaredNorm v = 1 at hv
      change b * L ≤ boxHessianForm (boxLagrangian p {2} boxZUnit) 0 v
      rw [box_tangent_curvature ε δ ht, hv, mul_one, hbL]
      exact min_le_right _ _
    · intro j hj
      fin_cases j
      · simpa using hb1
      · simpa using hb1
      · exact (hj (by simp)).elim
  have hb : b ∈ bkMarginBounds boxGenerators p :=
    ⟨hb0, hb1, fun x hx => by
      rw [hzero, Set.mem_singleton_iff] at hx
      subst x
      exact ⟨{2}, boxZUnit, hadm, hlocal⟩⟩
  have hupper : ∀ c ∈ insert 0 (bkMarginBounds boxGenerators p), c ≤ b := by
    intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact hb0
    rcases hc.2.2 0 (by rw [hzero]; exact Set.mem_singleton _) with ⟨J, multiplier, hJ, hm⟩
    change BoxAdmissible p 0 J multiplier at hJ
    obtain ⟨rfl, rfl⟩ := (box_admissible_origin ε δ J multiplier).mp hJ
    have hsc : c * L ≤ 1 := by
      simpa [L, boxZUnit, Matrix.cons_val] using hm.2.1 2 (by simp)
    let v : BKPoint 3 := ![1, 0, 0]
    have ht : BoxTangent 0 {2} v := (box_tangent_origin v).mpr rfl
    have hv : boxSquaredNorm v = 1 := by
      norm_num [boxSquaredNorm, Fin.sum_univ_three, v, Matrix.cons_val]
    have hcurv := hm.2.2.1 v ht hv
    change c * L ≤ boxHessianForm (boxLagrangian p {2} boxZUnit) 0 v at hcurv
    rw [box_tangent_curvature ε δ ht, hv, mul_one] at hcurv
    exact (le_div_iff₀ hLpos).mpr (le_min hsc hcurv)
  have heq : bkBeta boxGenerators p = b := by
    unfold bkBeta
    exact le_antisymm (csSup_le ⟨b, Set.mem_insert_of_mem _ hb⟩ hupper)
      (le_csSup ⟨b, hupper⟩ (Set.mem_insert_of_mem _ hb))
  rw [heq, box_beta_eq hε hδ]
  change min 1 (2 * ε) / coeffL1 (boxFamily ε δ) = _
  rw [box_family_coeff_l1 hε.le hδ.le]

private theorem box_kappa_agrees_eventually :
    (fun ε => bkKappa boxGenerators (boxCounterexampleFamily ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      boxCounterexampleKappa := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hδ : 0 < boxCounterexampleShift ε :=
    (box_growth_shift_spec (boxGrowthIndex ε)).1
  change 1 / bkBeta boxGenerators (boxFamily ε (boxCounterexampleShift ε)) =
    1 / boxBeta ε (boxCounterexampleShift ε)
  rw [box_beta_agrees hε hδ]

private theorem general_implies_box : wishpool_target_prop → claim := by
  intro general _ _ hfamily hlimit
  have hpositive : ∀ ε : ℝ, 0 < ε → bkBoundaryHessian boxGenerators
      (boxCounterexampleFamily ε) ∧
      IsLeast {d : ℕ | bkPutinarAtMost boxGenerators d (boxCounterexampleFamily ε)}
        (boxCounterexampleDegree ε) := by
    intro ε hε
    exact (hfamily ε hε).2
  obtain ⟨a, ha, hO⟩ := general 3 3 boxGenerators boxCounterexampleFamily
    boxCounterexampleDegree hpositive (hlimit.congr' box_kappa_agrees_eventually.symm)
  refine ⟨a, ha, ?_⟩
  exact hO.congr' EventuallyEq.rfl
    (box_kappa_agrees_eventually.mono (fun ε h => congrArg (fun x : ℝ => x ^ a) h))

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun general => result (general_implies_box general)
