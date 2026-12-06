noncomputable def wit22 (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 2 then (1) else
  if i = 1 ∧ j = 3 then (-2/3) else
  if i = 2 ∧ j = 1 then (-1) else
  if i = 3 ∧ j = 1 then (2/3) else
  0

noncomputable def wit33a (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 2 then (1) else
  if i = 1 ∧ j = 4 then (-7/8) else
  if i = 1 ∧ j = 5 then (3/10) else
  if i = 2 ∧ j = 1 then (-1) else
  if i = 2 ∧ j = 3 then (5/4) else
  if i = 2 ∧ j = 4 then (-5/16) else
  if i = 3 ∧ j = 2 then (-5/4) else
  if i = 4 ∧ j = 1 then (7/8) else
  if i = 4 ∧ j = 2 then (5/16) else
  if i = 5 ∧ j = 1 then (-3/10) else
  0

noncomputable def wit33b (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 3 then (1) else
  if i = 1 ∧ j = 4 then (-9/8) else
  if i = 1 ∧ j = 5 then (3/10) else
  if i = 2 ∧ j = 3 then (3/4) else
  if i = 2 ∧ j = 4 then (-3/16) else
  if i = 3 ∧ j = 1 then (-1) else
  if i = 3 ∧ j = 2 then (-3/4) else
  if i = 4 ∧ j = 1 then (9/8) else
  if i = 4 ∧ j = 2 then (3/16) else
  if i = 5 ∧ j = 1 then (-3/10) else
  0
