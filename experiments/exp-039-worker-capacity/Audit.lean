import Research.Projects.WorkerCapacity

open Research.WorkerCapacity

#eval (roundDown 10 4, roundUp 10 4)
#check roundDown_refuted
#check roundUp_verified
#print axioms roundDown_refuted
#print axioms roundUp_verified
